import Lean
import SNFCert.Cert.Parse
import SNFCert.Cert.Lemmas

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

private def natT : Expr := mkConst ``Nat
private def intT : Expr := mkConst ``Int

private abbrev IntTbl := IO.Ref (Std.HashMap Int Expr)

private def intE (tbl : IntTbl) (v : Int) : IO Expr := do
  if let some e := (← tbl.get)[v]? then return e
  let e := match v with
    | .ofNat k => mkApp (mkConst ``Int.ofNat) (mkRawNatLit k)
    | .negSucc k => mkApp (mkConst ``Int.negSucc) (mkRawNatLit k)
  tbl.modify (·.insert v e)
  return e

private def listE (lvl : Level) (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [lvl]) ty x acc) (mkApp (mkConst ``List.nil [lvl]) ty)

private def denseE (tbl : IntTbl) (M : DMat) : IO Expr := do
  let rows ← M.mapM fun row => do return listE 0 intT (← row.mapM (intE tbl))
  return listE 0 (mkApp (mkConst ``List [0]) intT) rows

private def sparseTy : Expr := mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) natT intT)

private def sparseE (tbl : IntTbl) (M : SMatA) : IO Expr := do
  let rows ← M.mapM fun row => do
    let ps ← row.mapM fun (j, v) => do
      return mkApp4 (mkConst ``Prod.mk [0, 0]) natT intT (mkRawNatLit j) (← intE tbl v)
    return listE 0 (mkApp2 (mkConst ``Prod [0, 0]) natT intT) ps
  return listE 0 sparseTy rows

private def intListE (tbl : IntTbl) (xs : Array Int) : IO Expr := do
  return listE 0 intT (← xs.mapM (intE tbl))

private def natListE (xs : List Nat) : Expr := listE 0 natT (xs.toArray.map mkNatLit)

/-- `of_decide_eq_true (Eq.refl true) : p`, the proof term of `decide +kernel`. -/
private def kernelDecide (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  return mkApp3 (mkConst ``of_decide_eq_true) p inst
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

/-! ## Pre-check (untrusted, elaborator side): readable errors before any kernel work -/

private def fmtDiff : Option (Nat × Nat × Int × Int) → String
  | some (i, j, a, b) => s!" (first difference at entry ({i},{j}): left side has {a}, right side has {b})"
  | none => ""

/-- Returns `T = U·A` as a sparse matrix, or an error message naming the failed identity. -/
private def precheck (c : Data) (d : Array Int) (sA sU sV sUi sVi : SMatA) : Except String SMatA := do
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
private def applyDecide (fn : Name) (args : Array Expr) (nhyps : Nat) :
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

private def hypNames : Name → Array String
  | `SNFCert.Cert.sparse_group =>
    #["shape/well-formedness of the sparse data", "U·A = T", "T·V = D", "U·Uinv = 1", "V·Vinv = 1",
      "free rank f of the statement equals the number of zero diagonal entries of D",
      "torsion list of the statement equals the |dᵢ| > 1 of D"]
  | _ =>
    #["U·A·V = D", "U·Uinv = 1", "V·Vinv = 1", "D is diagonal",
      "free rank f of the statement equals the number of zero diagonal entries of D",
      "torsion list of the statement equals the |dᵢ| > 1 of D"]

/-- Add `theorem declName : type := value` with the kernel; on failure the environment is restored and
the failing hypothesis is located by re-checking each one separately. -/
private def addCertTheorem (declName : Name) (fn : Name) (type value : Expr) (props : Array Expr) (proofs : Array Expr) :
    CoreM Unit := do
  let env ← getEnv
  let decl := Declaration.thmDecl { name := declName, levelParams := [], type, value }
  if snfCert.verbose.get (← getOptions) then
    -- profiling only: time every hypothesis in its own kernel run (doubles the kernel work)
    let names := hypNames fn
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
    let names := hypNames fn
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
private def readCert (path : String) : CommandElabM String := do
  let p : System.FilePath := path
  if ← p.pathExists then return ← IO.FS.readFile p
  let here : System.FilePath := (← getFileName)
  if let some dir := here.parent then
    let q := dir / p
    if ← q.pathExists then return ← IO.FS.readFile q
  throwError "#snf_cert: cannot read the certificate file `{path}` (looked in the working directory and next to the Lean file)"

private def timeIt {α : Type} (verbose : Bool) (label : String) (x : CommandElabM α) : CommandElabM α := do
  let t0 ← IO.monoMsNow
  let r ← x
  if verbose then
    logInfo m!"#snf_cert: {label}: {(← IO.monoMsNow) - t0} ms"
  return r

/-- `#snf_cert "file.txt" [block "title-prefix" | block 3] [dense] as name`.

REVIEW: what the command declares.  Let `A` be the `m × n` matrix of the block read from the file (every entry parsed
from the text; `m`, `n` are the actual numbers of rows/columns, the header having been checked against them), and let
`d` be the diagonal of the block's `D`, `f` the number of `j < n` with `dⱼ = 0` (`dⱼ := 0` for `j ≥ m`) and `T` the list
of `|dⱼ|` with `|dⱼ| > 1`, in order.  The command adds
`theorem name : Nonempty (Coker (SparseMat.toMat m n A') ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i))`
where `A'` is the list of the non-zero entries `(column, value)` of every row of `A` (with `dense`: `toMat m n A` for
the dense list of lists).  `Coker X = ℤⁿ / rowspan X`.  The numbers `f` and `T` are computed here but are *checked by the
kernel* against `d`; the proof checks `U·A = T`, `T·V = diag d`, `U·Uinv = 1`, `V·Vinv = 1` (sparse) resp.
`U·A·V = D`, `U·Uinv = 1`, `V·Vinv = 1`, `D` diagonal (dense).  See `SNFCert/Cert/Lemmas.lean`. -/
syntax (name := snfCertCmd) "#snf_cert " str (&" block " (str <|> num))? (&" dense")? " as " ident : command

@[command_elab snfCertCmd] def elabSnfCert : CommandElab := fun stx => do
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
  let id := stx[5]
  let declName := (← getCurrNamespace) ++ id.getId
  if (← getEnv).contains declName then
    throwErrorAt id "#snf_cert: `{declName}` is already declared"
  let opts ← getOptions
  let verbose := snfCert.verbose.get opts
  let pre := snfCert.precheck.get opts
  -- 1. read and parse (untrusted)
  let text ← timeIt verbose "read file" (readCert path)
  let t0 ← IO.monoMsNow
  let c ← match parseCert text sel with
    | .ok c => pure c
    | .error e => throwError "#snf_cert: {path}: {e}"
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
  let mE := mkNatLit c.m
  let nE := mkNatLit c.n
  let fE := mkNatLit f
  let TE := natListE T
  -- 3. build terms and the proof
  let (type, value, props, proofs, fn) ← runTermElabM fun _ => do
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
      let fn := ``dense_group
      let (value, props, proofs) ← applyDecide fn #[mE, nE, fE, TE, AE, UE, VE, DE, UiE, ViE] 6
      return (← inferType value, value, props, proofs, fn)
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
      let fn := ``sparse_group
      let (value, props, proofs) ← applyDecide fn #[mE, nE, fE, TE, AE, UE, VE, UiE, ViE, TmE, dE] 7
      return (← inferType value, value, props, proofs, fn)
  if verbose then logInfo m!"#snf_cert: pre-check, term construction, instances: {(← IO.monoMsNow) - t1} ms"
  -- 4. the kernel checks it
  timeIt verbose "kernel" <| liftCoreM <| addCertTheorem declName fn type value props proofs
  -- bookkeeping: docstring, ranges, hover
  liftCoreM <| addDocStringCore declName
    s!"Generated by `#snf_cert \"{path}\"`: block `{c.title}`, A is {c.m} × {c.n}{if dense then " (dense)" else " (sparse)"}; \
free rank {f}, torsion invariants {T}. Proved by the kernel (see SNFCert/Cert/Cmd.lean)."
  addDeclarationRangesFromSyntax declName stx id
  logInfo m!"#snf_cert: {declName} : {c.m}×{c.n}, free rank {f}, torsion {toString T}{if c.invComputed then " (Uinv/Vinv computed by the elaborator, re-checked by the kernel)" else ""}"

end SNFCert.Cert
