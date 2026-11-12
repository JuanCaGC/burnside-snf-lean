import Lean
import SNFCert.Cert.Cmd
import SNFCert.Cert.GroupFile
import SNFCert.Lib.BCGeneric

/-!
# `#bc_cert group "g.txt" n 2 cert "c.txt" as T` (Task F4)

The user supplies **a group** (`GROUP 1` file, `docs/spec/formats.md`) and **a certificate** (`CERT 1` or the legacy
`certs/*.txt` format) for the relation matrix of `BC_n(G)`.  The command adds three declarations

```
def     T.table  : FinGroupTable                      := ⟨k, <rows of the file>, 0⟩                 -- the user's table
theorem T.isGroup : T.table.IsGroupTab                -- the kernel decides the group axioms
theorem T : Nonempty (BCModel n (FinGroupTable.enum T.table T.isGroup) ≃+ (Fin f → ℤ) × Π i : Fin L.length, ZMod (L.get i))
```

and nothing else; *there is no tactic script*.  The proof of `T` is an application of `bc_table_sparse` (default; the
sparse checker of task C1) or `bc_table_dense` (`dense`; Mathlib matrices) to terms built from the files, with every
hypothesis `of_decide_eq_true (Eq.refl true)` (what `decide +kernel` produces), so the **kernel** evaluates

* `T.table.IsGroupTab`                                   (group axioms of the table),
* `|relationRows| = m`, `|symbols| = k`                  (the shape of the model),
* `A = denseRows k (relationRows n)`                     (the certificate's `A` **is** the model's relation matrix),
* `U·A = T'`, `T'·V = D`, `U·Uinv = 1`, `V·Vinv = 1`     (the SNF identities; dense: `U·A·V = D`, `D` diagonal),
* `f = freeRank D`, `L = torsionInvariants D`.

The statement is built from the user's inputs: the table (group file), `n` (the command), and the numbers `f`, `L` read off
the diagonal of the certificate's `D`, which the kernel checks against the matrix `A` that it computes itself.  A wrong group,
a wrong certificate, a non-group table: the command fails and **no declaration remains** (the environment is restored).

Untrusted: the parsers, the optional elaborator-side pre-check (`snfCert.precheck`) and whoever produced the certificate.
-/

set_option linter.style.longLine false

open SNFCert SNFCert.BC SNFCert.Sparse

namespace SNFCert.Lib

open FinGroupTable

/-! ## The generic theorems the command instantiates -/

/-- **REVIEW (what `#bc_cert … dense` proves).**  For the group `Carrier T hT` of a Cayley table (`GroupTab.lean`) and `n`:
if the dense list `A` is the relation matrix that the model computes (`hA`, with `m` rows and `k` symbols, `hm` `hk`) and
`U A V = D`, `U Uinv = 1`, `V Vinv = 1`, `D` diagonal, then `BC_n(G) = BCModel n (enum T hT) ≃+ ℤ^f × Π ℤ/Lᵢ`, where `f`, `L`
are the free rank and the torsion list of the diagonal of `D` (`hf`, `hL`). -/
theorem bc_table_dense (T : FinGroupTable) (hT : T.IsGroupTab) (n m k f : ℕ) (L : List ℕ)
    (A U V D Ui Vi : List (List ℤ))
    (hm : (T.toGTab.relationRows n).length = m) (hk : (T.toGTab.symbols n).length = k)
    (hA : denseRows k (T.toGTab.relationRows n) = A)
    (hUAV : toMat m m U * toMat m k A * toMat k k V = toMat m k D)
    (hUUi : toMat m m U * toMat m m Ui = 1) (hVVi : toMat k k V * toMat k k Vi = 1)
    (hD : IsDiagRect (toMat m k D))
    (hf : freeRank (diagEntry (toMat m k D)) = f) (hL : torsionInvariants (diagEntry (toMat m k D)) = L) :
    Nonempty (BCModel n (enum T hT) ≃+ (Fin f → ℤ) × Π i : Fin L.length, ZMod (L.get i)) := by
  subst hf hL
  exact bc_of_table_data T hT n hm hk A U V D Ui Vi hA hUAV hUUi hVVi hD

/-- **REVIEW (what `#bc_cert` proves, sparse design).**  The same with a sparse certificate (`Sparse.SparseCertificate`:
`U·A = T'`, `T'·V = diag d`, `U·Uinv = 1`, `V·Vinv = 1`).  `hA` says that the dense view of the sparse `A` is the dense
relation matrix of the model.  `f`, `L` are the free rank and torsion list of `diag d`. -/
theorem bc_table_sparse (T : FinGroupTable) (hT : T.IsGroupTab) (n m k f : ℕ) (L : List ℕ)
    (A U V Ui Vi Tm : SparseMat) (d : List ℤ)
    (hm : (T.toGTab.relationRows n).length = m) (hk : (T.toGTab.symbols n).length = k)
    (hA : SparseMat.toDense m k A = denseRows k (T.toGTab.relationRows n))
    (h1 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m k).checkShape = true)
    (h2 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m k).checkUA = true)
    (h3 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m k).checkTV = true)
    (h4 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m k).checkUUinv = true)
    (h5 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m k).checkVVinv = true)
    (hf : freeRank (diagEntry (SparseMat.toMat m k (diagS m d))) = f)
    (hL : torsionInvariants (diagEntry (SparseMat.toMat m k (diagS m d))) = L) :
    Nonempty (BCModel n (enum T hT) ≃+ (Fin f → ℤ) × Π i : Fin L.length, ZMod (L.get i)) := by
  rw [← enum_tab T hT] at hm hk hA
  exact bc_of_sparse_check_inv (enum T hT) n hm hk (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m k) hA
    (SparseCertificate.check_of_parts h1 h2 h3 h4 h5) f L hf hL

end SNFCert.Lib

/-! ## The command -/

open Lean Elab Command Meta

namespace SNFCert.Lib

open SNFCert.Cert

register_option snfCert.precheck.model : Bool := {
  defValue := true
  descr := "#bc_cert: compare the certificate's A with the model's relation matrix in the interpreter (readable errors; slow for big groups)"
}

/-- The file's group as a `FinGroupTable` (untrusted conversion; the identity is index 0 by the file format). -/
def tableOfFile (g : GroupFile) : FinGroupTable :=
  ⟨g.order, g.table.toList.map (·.toList), 0⟩

/-- The model's relation rows and the number of symbols, computed by the interpreter (untrusted evaluation: the kernel
re-computes both before the theorem is accepted). -/
def modelOf (g : GroupFile) (n : Nat) : List SparseRow × Nat :=
  let tab := (tableOfFile g).toGTab
  (tab.relationRows n, (tab.symbols n).length)

/-- `Expr` of `FinGroupTable.mk size rows one` for the file's table (raw numerals). -/
def tableE (g : GroupFile) : Expr :=
  let rows := listE 0 (mkApp (mkConst ``List [0]) natT)
    (g.table.map fun r => listE 0 natT (r.map mkRawNatLit))
  mkApp3 (mkConst ``FinGroupTable.mk) (mkRawNatLit g.order) rows (mkRawNatLit 0)

/-- Names of the hypotheses of `bc_table_sparse` / `bc_table_dense`, after the arguments, for error messages. -/
def bcHypNames (dense : Bool) : Array String :=
  let common := #["the number of relation rows of the model equals m (the rows of the certificate's A)",
    "the number of symbols of the model equals k (the columns of the certificate's A)",
    "the certificate's A is the relation matrix of the model BCModel n (enum table) (entry by entry)"]
  let tail := #["free rank f of the statement equals the number of zero diagonal entries of D",
    "torsion list of the statement equals the |dᵢ| > 1 of D"]
  if dense then common ++ #["U·A·V = D", "U·Uinv = 1", "V·Vinv = 1", "D is diagonal"] ++ tail
  else common ++ #["shape/well-formedness of the sparse data", "U·A = T", "T·V = D", "U·Uinv = 1", "V·Vinv = 1"] ++ tail

/-- Add a declaration with the kernel, with `Elab.async := false`; on failure restore the environment and (if `props`
is non-empty) locate the failing hypothesis by re-adding each one as a throw-away theorem. -/
def addChecked (cmdName : String) (decl : Declaration) (names : Array String) (props proofs : Array Expr) :
    CoreM Unit := do
  let env ← getEnv
  try
    withOptions (fun o => o.set `Elab.async false) (addDecl decl)
  catch ex =>
    setEnv env
    let mut which := ""
    for i in [0:props.size] do
      let t := Declaration.thmDecl { name := `_snfcert_diag, levelParams := [], type := props[i]!, value := proofs[i]! }
      try
        withOptions (fun o => o.set `Elab.async false) (addDecl t)
        setEnv env
      catch _ =>
        setEnv env
        which := s!"the kernel rejected the check `{names[i]!}`"
        break
    let msg ← ex.toMessageData.toString
    let msg1 := (msg.splitOn "\n").headD ""
    throwError "{cmdName}: {if which == "" then "the kernel rejected the generated proof" else which} (kernel: {msg1})"

/-- First position where the dense matrix `c` differs from the model's dense rows (for error messages). -/
def firstDenseDiff (model : List (List Int)) (c : DMat) : Option String :=
  if model.length != c.size then
    some s!"the model has {model.length} relation rows, the certificate's A has {c.size}"
  else
    model.zipIdx.findSome? fun (r, i) =>
      let cr : Array Int := c.getD i #[]
      if r.length != cr.size then
        some s!"the model has {r.length} symbols (columns), the certificate's A has {cr.size}"
      else
        r.zipIdx.findSome? fun (v, j) =>
          if v != cr.getD j 0 then
            some s!"entry ({i},{j}) is {v} in the model's matrix and {cr.getD j 0} in the certificate's A"
          else none

/-- The shared back end of `#bc_cert` and `#bc_auto`: from the group file, `n` and the parsed certificate `c`, add
`name.table`, `name.isGroup`, `name`.  `model` is the model's rows if already computed. -/
def addBcDecls (stx idStx : Syntax) (srcCmd : String) (g : GroupFile) (n : Nat) (c : Data) (dense : Bool)
    (model : Option (List SparseRow × Nat)) (certLabel : String) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ idStx.getId
  let tabName := declName ++ `table
  let grpName := declName ++ `isGroup
  for nm in [declName, tabName, grpName] do
    if (← getEnv).contains nm then throwErrorAt idStx "{srcCmd}: `{nm}` is already declared"
  refuseKernelOff srcCmd
  let opts ← getOptions
  let verbose := snfCert.verbose.get opts
  let pre := snfCert.precheck.get opts
  let preModel := snfCert.precheck.model.get opts
  let env0 ← getEnv
  try
    -- 0. untrusted pre-checks with readable messages
    if pre then
      if let some msg := g.diagnose then
        throwError "{srcCmd}: the group file is not a group table: {msg}"
    if pre && preModel then
      let (rows, k) := model.getD (modelOf g n)
      if rows.length != c.m || k != c.n then
        throwError "{srcCmd}: the certificate does not match BC_{n}(G) for this group: the model has {rows.length} relation rows and {k} symbols (a {rows.length}×{k} matrix) but the certificate's A is {c.m}×{c.n}. (Is it the matrix of Theorem 5.2 or of `bc_direct`, or a different group or `n`? The Lean model has its own relation matrix, see docs/guide/library/tutorial_U2.md.)"
      if let some msg := firstDenseDiff (denseRows k rows) c.A then
        throwError "{srcCmd}: the certificate's A is not the relation matrix of BC_{n}(G) for this group: {msg}"
    let d ← match c.diag with
      | .ok d => pure d
      | .error (i, j, v) =>
        if pre || !dense then
          throwError "{srcCmd}: the certificate is not valid: D is not diagonal (entry ({i},{j}) = {v})"
        else pure ((Array.range (min c.m c.n)).map fun i => (c.D[i]!)[i]!)
    let (f, L) := invariants c.n d
    let tbl : IntTbl ← IO.mkRef {}
    let mE := mkNatLit c.m
    let kE := mkNatLit c.n
    let nE := mkNatLit n
    let fE := mkNatLit f
    let LE := natListE L
    let t0 ← IO.monoMsNow
    -- 1. the table and the kernel's proof that it is a group
    let tabConst := mkConst tabName
    let grpConst := mkConst grpName
    liftCoreM <| addChecked srcCmd (Declaration.defnDecl
      (mkDefinitionValEx tabName [] (mkConst ``FinGroupTable) (tableE g) .abbrev .safe [tabName])) #[] #[] #[]
    let grpTy := mkApp (mkConst ``FinGroupTable.IsGroupTab) tabConst
    let grpPf ← runTermElabM fun _ => kernelDecide grpTy
    liftCoreM <| addChecked srcCmd
      (Declaration.thmDecl { name := grpName, levelParams := [], type := grpTy, value := grpPf })
      #["the table satisfies the group axioms (shape, identity 0, inverses, associativity)"] #[grpTy] #[grpPf]
    -- 2. the main theorem
    let (type, value, props, proofs) ← runTermElabM fun _ => do
      if dense then
        let AE ← denseE tbl c.A
        let UE ← denseE tbl c.U
        let VE ← denseE tbl c.V
        let DE ← denseE tbl c.D
        let UiE ← denseE tbl c.Uinv
        let ViE ← denseE tbl c.Vinv
        if pre then
          match precheck c d (denseToSparse c.A) (denseToSparse c.U) (denseToSparse c.V) (denseToSparse c.Uinv) (denseToSparse c.Vinv) with
          | .ok _ => pure ()
          | .error e => throwError "{srcCmd}: {e}"
        let args := #[tabConst, grpConst, nE, mE, kE, fE, LE, AE, UE, VE, DE, UiE, ViE]
        let (value, props, proofs) ← applyDecide ``bc_table_dense args 9
        return (← inferType value, value, props, proofs)
      else
        let sA := denseToSparse c.A
        let sU := denseToSparse c.U
        let sV := denseToSparse c.V
        let sUi := denseToSparse c.Uinv
        let sVi := denseToSparse c.Vinv
        let sT ← if pre then
            match precheck c d sA sU sV sUi sVi with
            | .ok t => pure t
            | .error e => throwError "{srcCmd}: {e}"
          else pure (smul sU sA c.n)
        let args := #[tabConst, grpConst, nE, mE, kE, fE, LE, ← sparseE tbl sA, ← sparseE tbl sU, ← sparseE tbl sV,
          ← sparseE tbl sUi, ← sparseE tbl sVi, ← sparseE tbl sT, ← intListE tbl d]
        let (value, props, proofs) ← applyDecide ``bc_table_sparse args 10
        return (← inferType value, value, props, proofs)
    if verbose then logInfo m!"{srcCmd}: table, group axioms, terms: {(← IO.monoMsNow) - t0} ms"
    let t1 ← IO.monoMsNow
    liftCoreM <| addChecked srcCmd (Declaration.thmDecl { name := declName, levelParams := [], type, value })
      (bcHypNames dense) props proofs
    if verbose then logInfo m!"{srcCmd}: kernel (main theorem): {(← IO.monoMsNow) - t1} ms"
    liftCoreM <| addDocStringCore tabName
      s!"The Cayley table of `{g.label}` (order {g.order}) read by `{srcCmd}`: `rows[i][j]` = index of `i * j`, identity = 0."
    liftCoreM <| addDocStringCore grpName s!"Group axioms of `{tabName}`, decided by the kernel."
    liftCoreM <| addDocStringCore declName
      s!"Generated by `{srcCmd}`: BC_{n}({g.label}) (|G| = {g.order}); A is {c.m} × {c.n} ({certLabel}); free rank {f}, torsion invariants {L}. Proved by the kernel (SNFCert/Lib/BCCert.lean)."
    addDeclarationRangesFromSyntax declName stx idStx
    logInfo m!"{srcCmd}: {declName} : BC_{n}({g.label}) ≃+ ℤ^{f} × Π ℤ/dᵢ with d = {toString L}; A is {c.m}×{c.n} ({certLabel}){if c.invComputed then "; Uinv/Vinv computed by the elaborator, re-checked by the kernel" else ""}"
  catch e =>
    setEnv env0   -- nothing may remain of a failed command (table, group proof)
    throw e

/-- Read `path` relative to the working directory, else to the directory of the Lean file. -/
def readInput (cmdName what path : String) : CommandElabM String := do
  let p : System.FilePath := path
  if ← p.pathExists then return ← IO.FS.readFile p
  let here : System.FilePath := (← getFileName)
  if let some dir := here.parent then
    let q := dir / p
    if ← q.pathExists then return ← IO.FS.readFile q
  throwError "{cmdName}: cannot read the {what} file `{path}` (looked in the working directory and next to the Lean file)"

/-- Parse the group file (error messages carry the path). -/
def loadGroup (cmdName path : String) : CommandElabM GroupFile := do
  let text ← readInput cmdName "group" path
  match parseGroup text with
  | .ok g => pure g
  | .error e => throwError "{cmdName}: {path}: {e}"

/-- `#bc_cert group "g.txt" n 2 cert "c.txt" [dense] as T`.

REVIEW: what the command declares.  Let `G` be the group of the table in `g.txt` (`GROUP 1`: `order k`, `k` rows of `k`
indices, the entry `(i,j)` is the index of `i * j`, element `0` is the identity), `n` the number in the command, and let
`f`, `L` be the free rank and torsion list of the diagonal `D` of the certificate `c.txt` (`f` = number of zero entries
among the first `ncols` diagonal entries, `L` = the `|dⱼ| > 1`, in order).  The command declares
* `T.table : FinGroupTable` — the table of the file (`size = k`, `rows`, `one = 0`);
* `T.isGroup : T.table.IsGroupTab` — the group axioms, decided by the kernel;
* `T : Nonempty (BCModel n (FinGroupTable.enum T.table T.isGroup) ≃+ (Fin f → ℤ) × Π i : Fin L.length, ZMod (L.get i))`,
where `BCModel n E` is the REVIEW'd definition of `BC_n(G)` (`SNFCert/BC/Model.lean`), `E` enumerates the elements of the
group in the order of the table.  The kernel checks that the certificate's `A` equals `denseRows (relationRows n)`
computed by the model **itself** from the table; the file's `A` does not appear in the statement and is not trusted. -/
syntax (name := bcCertCmd) "#bc_cert " &"group " str &" n " num &" cert " str (&" dense")? " as " ident : command

@[command_elab bcCertCmd] def elabBcCert : CommandElab := fun stx => do
  refuseKernelOff "#bc_cert"
  let some gpath := stx[2].isStrLit? | throwUnsupportedSyntax
  let some n := stx[4].isNatLit? | throwUnsupportedSyntax
  let some cpath := stx[6].isStrLit? | throwUnsupportedSyntax
  let dense := !stx[7].isNone
  let id := stx[9]
  let g ← loadGroup "#bc_cert" gpath
  let ctext ← readInput "#bc_cert" "certificate" cpath
  let c ← match parseCert ctext none with
    | .ok c => pure c
    | .error e => throwError "#bc_cert: {cpath}: {e}"
  addBcDecls stx id "#bc_cert" g n c dense none s!"certificate `{cpath}`, block `{c.title}`"

end SNFCert.Lib
