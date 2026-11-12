import Lean
import SNFCert.Cert.Parse
import SNFCert.Cert.Lemmas
import SNFCert.Cert.Target

/-!
# `#snf_cert "cert.txt" as myThm` (Task L1)

```lean
#snf_cert "certs/c2s3_certificate.txt" as C2S3_group
#snf_cert "certs/snf_certificates.txt" block "S_4" as S4_group     -- file with several blocks (by title prefix or 0-based index)
#snf_cert "certs/s5_n2.txt" dense as S5_group_dense                 -- design (a): dense Mathlib matrices in the kernel
```

At elaboration time the command reads the text file (`IO.FS.readFile`; relative to the working directory, else to the
directory of the Lean file), parses it (`SNFCert.Cert.Parse`), and adds the theorem

```
theorem myThm : Nonempty (Coker (SparseMat.toMat m n A) ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i))   -- default
theorem myThm : Nonempty (Coker (toMat m n A)           ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i))   -- `dense`
```

where `m n`, the literal matrix `A`, `f` and the list `T` are *terms built from the file*, with the proof
`SNFCert.Cert.sparse_group …` (resp. `dense_group …`) whose hypotheses are `of_decide_eq_true (Eq.refl true)` (what
`decide +kernel` produces) so that the **kernel** evaluates every check.  The declaration is added with `addDecl`
(no tactic, no compiled-code evaluation of the proof, no new axiom).  See `docs/reports/L1_snf_cert_cmd.md` for what has to be trusted.

* `set_option snfCert.precheck false` skips the elaborator-side (untrusted) pre-check, so that a corrupted file is
  rejected by the *kernel* (used by the negative tests).  With the default (`true`) a corrupted file gives a
  precise message before any kernel work.
* `set_option snfCert.verbose true` logs the phases and their times.
* If the kernel rejects the declaration, nothing is added (the environment is restored) and the message names the
  failing check.
-/

open Lean Elab Command Meta

namespace SNFCert.Cert

register_option snfCert.precheck : Bool := {
  defValue := true
  descr := "#snf_cert: run the (untrusted) elaborator-side check of the certificate first, for readable errors"
}

register_option snfCert.verbose : Bool := {
  defValue := false
  descr := "#snf_cert: log phases and timings"
}

/-! ## Building `Expr`s for the data

Integers are `Int.ofNat k` / `Int.negSucc k` with *raw* numerals (`-1` literals cost ≈ 0.1 s of typeclass
inference each, Task C1); equal integers share one `Expr` (pointer sharing makes the kernel's caches effective). -/

def natT : Expr := mkConst ``Nat
def intT : Expr := mkConst ``Int

abbrev IntTbl := IO.Ref (Std.HashMap Int Expr)

def intE (tbl : IntTbl) (v : Int) : IO Expr := do
  if let some e := (← tbl.get)[v]? then return e
  let e := match v with
    | .ofNat k => mkApp (mkConst ``Int.ofNat) (mkRawNatLit k)
    | .negSucc k => mkApp (mkConst ``Int.negSucc) (mkRawNatLit k)
  tbl.modify (·.insert v e)
  return e

def listE (lvl : Level) (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [lvl]) ty x acc) (mkApp (mkConst ``List.nil [lvl]) ty)

def denseE (tbl : IntTbl) (M : DMat) : IO Expr := do
  let rows ← M.mapM fun row => do return listE 0 intT (← row.mapM (intE tbl))
  return listE 0 (mkApp (mkConst ``List [0]) intT) rows

def sparseTy : Expr := mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) natT intT)

def sparseE (tbl : IntTbl) (M : SMatA) : IO Expr := do
  let rows ← M.mapM fun row => do
    let ps ← row.mapM fun (j, v) => do
      return mkApp4 (mkConst ``Prod.mk [0, 0]) natT intT (mkRawNatLit j) (← intE tbl v)
    return listE 0 (mkApp2 (mkConst ``Prod [0, 0]) natT intT) ps
  return listE 0 sparseTy rows

def intListE (tbl : IntTbl) (xs : Array Int) : IO Expr := do
  return listE 0 intT (← xs.mapM (intE tbl))

def natListE (xs : List Nat) : Expr := listE 0 natT (xs.toArray.map mkNatLit)

/-- `of_decide_eq_true (Eq.refl true) : p`, the proof term of `decide +kernel`. -/
def kernelDecide (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  return mkApp3 (mkConst ``of_decide_eq_true) p inst
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

/-! ## Pre-check (untrusted, elaborator side): readable errors before any kernel work -/

def fmtDiff : Option (Nat × Nat × Int × Int) → String
  | some (i, j, a, b) => s!" (first difference at entry ({i},{j}): left side has {a}, right side has {b})"
  | none => ""

/-- Returns `T = U·A` as a sparse matrix, or an error message naming the failed identity. -/
def precheck (c : Data) (d : Array Int) (sA sU sV sUi sVi : SMatA) : Except String SMatA := do
  let sT := smul sU sA c.n
  let sTV := smul sT sV c.n
  let sD := diagSparse c.m d
  if sTV != sD then
    throw s!"the certificate is not valid: U·A·V ≠ D{fmtDiff (firstDiff sTV sD)}"
  if smul sU sUi c.m != sparseIdentity c.m then
    throw s!"the certificate is not valid: U·Uinv ≠ 1{fmtDiff (firstDiff (smul sU sUi c.m) (sparseIdentity c.m))}"
  if smul sV sVi c.n != sparseIdentity c.n then
    throw s!"the certificate is not valid: V·Vinv ≠ 1{fmtDiff (firstDiff (smul sV sVi c.n) (sparseIdentity c.n))}"
  return sT

/-! ## Adding the declaration -/

/-- Apply `fn` to `args`, then prove every remaining hypothesis (`h₁ … hₖ`, in order) by kernel `decide`.
Returns the proof term and the hypotheses' statements (for diagnostics). -/
def applyDecide (fn : Name) (args : Array Expr) (nhyps : Nat) :
    MetaM (Expr × Array Expr × Array Expr) := do
  let mut cur := mkAppN (mkConst fn) args
  let mut props := #[]
  let mut proofs := #[]
  for _ in [0:nhyps] do
    let ty ← inferType cur
    let p := ty.bindingDomain!
    let pf ← kernelDecide p
    props := props.push p
    proofs := proofs.push pf
    cur := mkApp cur pf
  return (cur, props, proofs)

partial def hypNames : Name → Array String
  | `SNFCert.Cert.sparse_group =>
    #["shape/well-formedness of the sparse data", "U·A = T", "T·V = D", "U·Uinv = 1", "V·Vinv = 1",
      "free rank f of the statement equals the number of zero diagonal entries of D",
      "torsion list of the statement equals the |dᵢ| > 1 of D"]
  | `SNFCert.Cert.sparse_group_target =>
    #["the matrix of the certificate file equals the TARGET matrix (entry by entry)"] ++ hypNames ``sparse_group
  | `SNFCert.Cert.sparse_group_list =>
    #["the target list has exactly m rows of n entries"] ++ hypNames ``sparse_group_target
  | `SNFCert.Cert.dense_group_target =>
    #["the certificate's A has exactly m rows of n entries",
      "the matrix of the certificate file equals the TARGET matrix (entry by entry)"] ++ hypNames ``dense_group
  | `SNFCert.Cert.dense_group_list =>
    #["the target list has exactly m rows of n entries"] ++ hypNames ``dense_group_target
  | _ =>
    #["U·A·V = D", "U·Uinv = 1", "V·Vinv = 1", "D is diagonal",
      "free rank f of the statement equals the number of zero diagonal entries of D",
      "torsion list of the statement equals the |dᵢ| > 1 of D"]

/-- Add `theorem declName : type := value` with the kernel; on failure the environment is restored and
the failing hypothesis is located by re-checking each one separately. -/
def addCertTheorem (declName : Name) (fn : Name) (type value : Expr) (props : Array Expr) (proofs : Array Expr)
    (names : Array String := hypNames fn) : CoreM Unit := do
  let env ← getEnv
  let decl := Declaration.thmDecl { name := declName, levelParams := [], type, value }
  if snfCert.verbose.get (← getOptions) then
    -- profiling only: time every hypothesis in its own kernel run (doubles the kernel work)
    for i in [0:props.size] do
      let t0 ← IO.monoMsNow
      let t := Declaration.thmDecl { name := declName ++ `_prof, levelParams := [], type := props[i]!, value := proofs[i]! }
      try withOptions (fun o => o.set `Elab.async false) (addDecl t) catch _ => pure ()
      setEnv env
      logInfo m!"#snf_cert:   kernel, {names[i]!}: {(← IO.monoMsNow) - t0} ms"
  try
    withOptions (fun o => o.set `Elab.async false) (addDecl decl)
  catch ex =>
    setEnv env
    -- locate the failing hypothesis (extra kernel work, only on the failure path)
    let mut which := ""
    for i in [0:props.size] do
      let t := Declaration.thmDecl { name := declName ++ `_diag, levelParams := [], type := props[i]!, value := proofs[i]! }
      try
        withOptions (fun o => o.set `Elab.async false) (addDecl t)
        setEnv env
      catch _ =>
        setEnv env
        which := s!"the kernel rejected the check `{names[i]!}`"
        break
    let msg ← ex.toMessageData.toString
    let msg1 := (msg.splitOn "\n").headD ""
    throwError "#snf_cert: {if which == "" then "the kernel rejected the generated proof" else which} (kernel: {msg1})"

/-- Read `path` (relative to the working directory, else to the directory of the current Lean file). -/
def readCert (path : String) : CommandElabM String := do
  let p : System.FilePath := path
  if ← p.pathExists then return ← IO.FS.readFile p
  let here : System.FilePath := (← getFileName)
  if let some dir := here.parent then
    let q := dir / p
    if ← q.pathExists then return ← IO.FS.readFile q
  throwError "#snf_cert: cannot read the certificate file `{path}` (looked in the working directory and next to the Lean file)"

def timeIt {α : Type} (verbose : Bool) (label : String) (x : CommandElabM α) : CommandElabM α := do
  let t0 ← IO.monoMsNow
  let r ← x
  if verbose then
    logInfo m!"#snf_cert: {label}: {(← IO.monoMsNow) - t0} ms"
  return r

/-! ## Target matrix (task L6): untrusted evaluation of the user's term

The target is a Lean term; to give a readable message *before* any kernel work we evaluate it with the **kernel's `whnf`**
(`Lean.Kernel.whnf`, no `unsafe`, no compiled code) down to integers.  Nothing from this evaluation enters the proof: the
statement contains the user's term itself and the kernel proves `file matrix = target` (`Target.lean`). -/

/-- Kernel weak-head normal form (untrusted use: evaluation for error messages). -/
def kwhnf (e : Expr) : MetaM Expr := do
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok r => return r
  | .error ex => throwError "kernel evaluation failed: {ex.toMessageData (← getOptions)}"

/-- Evaluate a `Nat` term to a numeral with the kernel. -/
def kNat (e : Expr) : MetaM Nat := do
  match (← kwhnf e) with
  | .lit (.natVal k) => return k
  | r => throwError "cannot evaluate `{e}` to a natural number (got `{r}`)"

/-- Evaluate an `Int` term to an integer with the kernel. -/
def kInt (e : Expr) : MetaM Int := do
  let r ← kwhnf e
  if r.isAppOfArity ``Int.ofNat 1 then return Int.ofNat (← kNat r.appArg!)
  else if r.isAppOfArity ``Int.negSucc 1 then return Int.negSucc (← kNat r.appArg!)
  else throwError "cannot evaluate `{e}` to an integer (got `{r}`)"

/-- The elements of a `List α` term (kernel evaluation of the spine only). -/
partial def kList (e : Expr) : MetaM (Array Expr) := do
  let rec go (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let r ← kwhnf e
    if r.isAppOfArity ``List.cons 3 then go r.appArg! (acc.push r.appFn!.appArg!)
    else if r.isAppOfArity ``List.nil 1 then return acc
    else throwError "cannot evaluate a list (got `{r}`)"
  go e #[]

/-- A `List (List ℤ)` term as an array of rows. -/
def kRows (e : Expr) : MetaM (Array (Array Int)) := do
  (← kList e).mapM fun r => do (← kList r).mapM kInt

/-- The kernel is the only check behind the three commands (`#snf_cert`, `#bc_cert`, `#bc_auto`): with the debug option that
switches the kernel's type checker off, `addDecl` would accept the `decide +kernel`-style proofs unchecked and
`#print axioms` would not show it.  The commands therefore refuse to run under that option (audit finding A3). -/
def refuseKernelOff (cmd : String) : CommandElabM Unit := do
  if debug.skipKernelTC.get (← getOptions) then  -- ci-allow: kernel-off guard
    throwError "{cmd}: refusing to run with `debug.skipKernelTC` set: the kernel check is the only thing that makes the resulting theorem trustworthy"  -- ci-allow: kernel-off guard

/-- What the user wrote after `target`. -/
structure Target where
  /-- `true`: a `List (List ℤ)` (statement about `toMat m n Td`); `false`: a `Matrix (Fin m) (Fin n) ℤ` (statement about it) -/
  isList : Bool
  /-- the elaborated term -/
  expr : Expr
  /-- `m`, `n` as they appear in the statement (numerals for a list; read off the type for a matrix) -/
  mE : Expr
  nE : Expr
  /-- the target's entries as evaluated by the kernel's `whnf`, if that worked (untrusted, for messages only) -/
  entries : Option (Array (Array Int))
  /-- the number of columns as evaluated by `whnf`, if that worked (untrusted, for messages only; needed when there are
  no rows to read it from and `n` is not a numeral, e.g. `Matrix (Fin 0) (Fin (1 + 1)) ℤ`) -/
  cols : Option Nat := none

/-- The only axioms a `target` term (and the definitions it mentions) may depend on. -/
def allowedTargetAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Audit 2, finding 3: reject a target whose elaborated term depends (transitively, through the constants it mentions) on any
further axiom besides `propext`, `Classical.choice`, `Quot.sound`.  This covers the axiom behind a hole in a term (`sorryAx`), user-declared
axioms (say one of type `True` applied as `(fun _ : True => M) it`), `Lean.ofReduceBool`/`trustCompiler`, … : the theorem proved by `#snf_cert` contains the
target term, so its axioms would otherwise show up in `#print axioms` of the result although the certificate is fine.  Always on
(independent of `snfCert.precheck`). -/
def checkTargetAxioms (e : Expr) : TermElabM Unit := do
  let mut bad : Array Name := #[]
  for c in e.getUsedConstants do
    for ax in ← collectAxioms c do
      if !allowedTargetAxioms.contains ax && !bad.contains ax then bad := bad.push ax
  unless bad.isEmpty do
    throwError "#snf_cert: the target term depends on the axiom(s) {bad.toList.map (s!"`{·}`")}; a target may only use propext, Classical.choice and Quot.sound (a target with a hole or an extra axiom would put it into the theorem)"

/-- Elaborate the target.  A dense `List (List ℤ)` is tried first, then `Matrix (Fin ?m) (Fin ?n) ℤ`.  (Sparse data: write
`SparseMat.toMat m n rows`, which is a matrix.) -/
def elabTarget (ts : Syntax) (pre : Bool) : TermElabM Target := do
  let listTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) intT)
  let tryElab (ty : Expr) : TermElabM (Except Exception Expr) := do
    let s ← saveState
    try
      let e ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTermEnsuringType ts (some ty)
      return .ok (← instantiateMVars e)
    catch ex => s.restore; return .error ex
  match ← tryElab listTy with
  | .ok e =>
    if e.hasMVar then throwError "#snf_cert: the target `{e}` still has metavariables; add type ascriptions"
    checkTargetAxioms e
    let entries ← try
        pure (some (← kRows e))
      catch ex =>
        if pre then logWarning m!"#snf_cert: could not evaluate the target in the elaborator ({ex.toMessageData}); the kernel will decide"
        pure none
    -- dimensions of the statement: the shape of the list (a kernel-checked `WF m n` makes them honest)
    let (m, n) := match entries with
      | some rows => (rows.size, (rows.getD 0 #[]).size)
      | none => (0, 0)
    if entries.isNone then
      throwError "#snf_cert: cannot determine the shape of the target list (evaluation failed)"
    return { isList := true, expr := e, mE := mkNatLit m, nE := mkNatLit n, entries }
  | .error _ =>
    let mM ← mkFreshExprMVar (some natT)
    let nM ← mkFreshExprMVar (some natT)
    let matTy ← mkAppM ``Matrix #[mkApp (mkConst ``Fin) mM, mkApp (mkConst ``Fin) nM, intT]
    match ← tryElab matTy with
    | .ok e =>
      let mE ← instantiateMVars mM
      let nE ← instantiateMVars nM
      if e.hasMVar || mE.hasMVar || nE.hasMVar then
        throwError "#snf_cert: the target `{e}` still has metavariables; add type ascriptions, e.g. `(!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ)`"
      checkTargetAxioms e
      let (entries, cols) ← try
          let m ← kNat mE
          let n ← kNat nE
          let finM := mkApp (mkConst ``Fin) mE
          let finN := mkApp (mkConst ``Fin) nE
          let view ← withLocalDeclD `i finM fun i => do
            let inner ← withLocalDeclD `j finN fun j => mkLambdaFVars #[j] (mkApp2 e i j)
            let row ← mkAppM ``List.map #[inner, ← mkAppM ``List.finRange #[nE]]
            let rowFn ← mkLambdaFVars #[i] row
            mkAppM ``List.map #[rowFn, ← mkAppM ``List.finRange #[mE]]
          let rows ← kRows view
          unless rows.size == m && rows.all (·.size == n) do throwError "unexpected shape"
          pure (some rows, some n)
        catch ex =>
          if pre then logWarning m!"#snf_cert: could not evaluate the target in the elaborator ({ex.toMessageData}); the kernel will decide"
          pure (none, none)
      return { isList := false, expr := e, mE, nE, entries, cols }
    | .error ex =>
      throwError "#snf_cert: the target must be a `Matrix (Fin m) (Fin n) ℤ` or a `List (List ℤ)` (dense rows; for sparse rows write `SparseMat.toMat m n rows`). Elaboration as a matrix failed with:\n{ex.toMessageData}"

/-- Elaborator-side (untrusted) comparison of the certificate's `A` with the target: dimensions, then the first entry that
differs.  The kernel repeats the comparison in the proof (`hM`). -/
def checkTarget (c : Data) (t : Target) : Except String Unit := do
  let some rows := t.entries | return ()
  let m := rows.size
  -- a `0 × n` matrix target has no rows to read `n` from: use `n` as evaluated from its type (elaborator side only)
  let n := if rows.isEmpty then (t.cols <|> t.nE.nat?).getD 0 else rows[0]!.size
  if t.isList then
    for h : i in [0:rows.size] do
      if rows[i].size != n then
        throw s!"the target list is ragged: row {i} has {rows[i].size} entries, row 0 has {n}"
  if m != c.m || n != c.n then
    throw s!"the certificate is not for the target matrix: the target is {m}×{n} but the certificate's A is {c.m}×{c.n}"
  for i in [0:m] do
    for j in [0:n] do
      let a := (c.A[i]!)[j]!
      let b := (rows[i]!)[j]!
      if a != b then
        throw s!"the certificate is not for the target matrix: first differing entry ({i},{j}): the certificate's A has {a}, the target has {b}"

/-- `#snf_cert "file.txt" [block "title-prefix" | block 3] [dense] [strict] [target <term>] as name`.

REVIEW: what the command declares.  Let `A` be the `m × n` matrix of the block read from the file (every entry parsed
from the text; `m`, `n` are the actual numbers of rows/columns, the header having been checked against them), and let
`d` be the diagonal of the block's `D`, `f` the number of `j < n` with `dⱼ = 0` (`dⱼ := 0` for `j ≥ m`) and `T` the list
of `|dⱼ|` with `|dⱼ| > 1`, in order.  The command adds
`theorem name : Nonempty (Coker (SparseMat.toMat m n A') ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i))`
where `A'` is the list of the non-zero entries `(column, value)` of every row of `A` (with `dense`: `toMat m n A` for
the dense list of lists).  `Coker X = ℤⁿ / rowspan X`.  The numbers `f` and `T` are computed here but are *checked by the
kernel* against `d`; the proof checks `U·A = T`, `T·V = diag d`, `U·Uinv = 1`, `V·Vinv = 1` (sparse) resp.
`U·A·V = D`, `U·Uinv = 1`, `V·Vinv = 1`, `D` diagonal (dense).  See `SNFCert/Cert/Lemmas.lean`.

With `target t` (task L6; `Target.lean`) the statement is about the user's matrix instead: `t : Matrix (Fin m) (Fin n) ℤ`
(statement `Coker t ≃+ …`) or `t : List (List ℤ)` with exactly `m` rows of `n` entries (statement `Coker (toMat m n t) ≃+ …`),
and the kernel additionally proves that the matrix of the file equals `t` entry by entry; a certificate of another
matrix is rejected.  With `strict` the kernel also checks that `d` is a Smith diagonal (`d₀ ∣ d₁ ∣ …`, all `≥ 0`) and the
statement becomes `Nonempty (…) ∧ List.IsChain (· ∣ ·) T`. -/
-- `" as "` is deliberately a reserved token (not `&" as "`): it is what ends the `target` term.  With a non-reserved
-- `as`, `target M as name` parses `M as name` as an application (tried on 11 Nov 2026, audit finding A4).  The price is
-- that `as` cannot be used as an identifier in files that import this command.
syntax (name := snfCertCmd) "#snf_cert " str (&" block " (str <|> num))? (&" dense")? (&" strict")?
    (&" target " term)? " as " ident : command

@[command_elab snfCertCmd] def elabSnfCert : CommandElab := fun stx => do
  refuseKernelOff "#snf_cert"
  let some path := stx[1].isStrLit? | throwUnsupportedSyntax
  let sel : Option (Nat ⊕ String) :=
    if stx[2].isNone then none
    else
      let a := stx[2][1]
      match a.isStrLit?, a.isNatLit? with
      | some s, _ => some (.inr s)
      | _, some k => some (.inl k)
      | _, _ => none
  let dense := !stx[3].isNone
  let strict := !stx[4].isNone
  let targetStx : Option Syntax := if stx[5].isNone then none else some stx[5][1]
  let id := stx[7]
  let declName := (← getCurrNamespace) ++ id.getId
  if (← getEnv).contains declName then
    throwErrorAt id "#snf_cert: `{declName}` is already declared"
  let opts ← getOptions
  let verbose := snfCert.verbose.get opts
  let pre := snfCert.precheck.get opts
  -- 1. read and parse (untrusted)
  let text ← timeIt verbose "read file" (readCert path)
  let t0 ← IO.monoMsNow
  let (c, unselected) ← match parseCertInfo text sel with
    | .ok r => pure r
    | .error e => throwError "#snf_cert: {path}: {e}"
  if !unselected.isEmpty then
    logInfo m!"#snf_cert: {path}: validated only the selected block `{c.title}`; NOT validated (never checked): {unselected.toList.map (s!"`{·}`")}"
  if verbose then logInfo m!"#snf_cert: parse: {(← IO.monoMsNow) - t0} ms"
  let t1 ← IO.monoMsNow
  -- 2. diagonal and invariants (untrusted; the kernel re-checks them)
  let d ← match c.diag with
    | .ok d => pure d
    | .error (i, j, v) =>
      -- the sparse checker only ever sees the diagonal of `D`, so an off-diagonal entry would be silently ignored:
      -- always an error there.  The dense checker has `IsDiagRect` in the kernel; with `precheck false` let it judge.
      if pre || !dense then
        throwError "#snf_cert: {path}: the certificate is not valid: D is not diagonal (entry ({i},{j}) = {v})"
      else
        -- let the kernel judge: take the diagonal anyway
        pure ((Array.range (min c.m c.n)).map fun i => (c.D[i]!)[i]!)
  let (f, T) := invariants c.n d
  let tbl : IntTbl ← IO.mkRef {}
  let fE := mkNatLit f
  let TE := natListE T
  -- 3. build terms and the proof
  let (type, value, props, proofs, fn, names) ← runTermElabM fun _ => do
    -- 3a. the target (task L6): `none` = the statement is about the matrix of the file (L1 behaviour)
    let tgt? ← match targetStx with
      | none => pure none
      | some ts => do
        let t ← elabTarget ts pre
        if pre then
          match checkTarget c t with
          | .ok () => pure ()
          | .error e => throwError "#snf_cert: {path}: {e}"
        pure (some t)
    let mE := match tgt? with | some t => t.mE | none => mkNatLit c.m
    let nE := match tgt? with | some t => t.nE | none => mkNatLit c.n
    let (value, props, proofs, fn) ← do
      if dense then
        let AE ← denseE tbl c.A
        let UE ← denseE tbl c.U
        let VE ← denseE tbl c.V
        let DE ← denseE tbl c.D
        let UiE ← denseE tbl c.Uinv
        let ViE ← denseE tbl c.Vinv
        if pre then
          -- same untrusted check as for the sparse design (cheap), for readable errors
          let sA := denseToSparse c.A
          match precheck c d sA (denseToSparse c.U) (denseToSparse c.V) (denseToSparse c.Uinv) (denseToSparse c.Vinv) with
          | .ok _ => pure ()
          | .error e => throwError "#snf_cert: {path}: {e}"
        match tgt? with
        | none =>
          let fn := ``dense_group
          let (value, props, proofs) ← applyDecide fn #[mE, nE, fE, TE, AE, UE, VE, DE, UiE, ViE] 6
          pure (value, props, proofs, fn)
        | some t =>
          let fn := if t.isList then ``dense_group_list else ``dense_group_target
          let (value, props, proofs) ← applyDecide fn #[mE, nE, fE, TE, t.expr, AE, UE, VE, DE, UiE, ViE]
            (if t.isList then 9 else 8)
          pure (value, props, proofs, fn)
      else
        let sA := denseToSparse c.A
        let sU := denseToSparse c.U
        let sV := denseToSparse c.V
        let sUi := denseToSparse c.Uinv
        let sVi := denseToSparse c.Vinv
        let sT ← if pre then
            match precheck c d sA sU sV sUi sVi with
            | .ok t => pure t
            | .error e => throwError "#snf_cert: {path}: {e}"
          else pure (smul sU sA c.n)
        let AE ← sparseE tbl sA
        let UE ← sparseE tbl sU
        let VE ← sparseE tbl sV
        let UiE ← sparseE tbl sUi
        let ViE ← sparseE tbl sVi
        let TmE ← sparseE tbl sT
        let dE ← intListE tbl d
        match tgt? with
        | none =>
          let fn := ``sparse_group
          let (value, props, proofs) ← applyDecide fn #[mE, nE, fE, TE, AE, UE, VE, UiE, ViE, TmE, dE] 7
          pure (value, props, proofs, fn)
        | some t =>
          let fn := if t.isList then ``sparse_group_list else ``sparse_group_target
          let (value, props, proofs) ← applyDecide fn #[mE, nE, fE, TE, t.expr, AE, UE, VE, UiE, ViE, TmE, dE]
            (if t.isList then 9 else 8)
          pure (value, props, proofs, fn)
    let mut names := hypNames fn
    -- 3b. strict mode (task L6): the diagonal is a Smith diagonal; the statement gains `∧ List.IsChain (· ∣ ·) T`
    if strict then
      -- the last hypothesis is `torsionInvariants (diagEntry …) = T`
      let hTprop := props.back!
      let tors := hTprop.appFn!.appArg!
      let sProp ← mkAppM ``SmithDiag #[tors.appArg!]
      let sPf ← kernelDecide sProp
      let value' ← mkAppM ``strictify #[proofs.back!, sPf, value]
      names := names.push "the diagonal of D is a Smith diagonal (d₀ ∣ d₁ ∣ …, all ≥ 0)"
      return (← inferType value', value', props.push sProp, proofs.push sPf, fn, names)
    return (← inferType value, value, props, proofs, fn, names)
  if verbose then logInfo m!"#snf_cert: pre-check, term construction, instances: {(← IO.monoMsNow) - t1} ms"
  -- 4. the kernel checks it
  timeIt verbose "kernel" <| liftCoreM <| addCertTheorem declName fn type value props proofs names
  -- bookkeeping: docstring, ranges, hover
  liftCoreM <| addDocStringCore declName
    s!"Generated by `#snf_cert \"{path}\"`: block `{c.title}`, A is {c.m} × {c.n}{if dense then " (dense)" else " (sparse)"}\
{if targetStx.isSome then ", statement about the user's TARGET matrix (the kernel checked that the file's A equals it)" else ""}\
{if strict then ", strict (Smith divisibility chain checked)" else ""}; \
free rank {f}, torsion invariants {T}. Proved by the kernel (see SNFCert/Cert/Cmd.lean)."
  addDeclarationRangesFromSyntax declName stx id
  logInfo m!"#snf_cert: {declName} : {c.m}×{c.n}, free rank {f}, torsion {toString T}{if c.invComputed then " (Uinv/Vinv computed by the elaborator, re-checked by the kernel)" else ""}{if targetStx.isSome then " (matrix checked against the target)" else ""}{if strict then " (strict: Smith chain checked)" else ""}"

end SNFCert.Cert
