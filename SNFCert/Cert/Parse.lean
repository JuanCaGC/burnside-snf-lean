/-!
# `cert v0`: pure parser for the plain-text SNF certificate files (`certs/*.txt`)

**Everything in this file is UNTRUSTED glue** (it runs at elaboration time, in the interpreter, and its output is
only ever used to *build terms* that the Lean kernel then checks).  A bug here can make a command fail or
produce a statement about a different matrix than the one the user meant, but it can never make a false
theorem be accepted: the kernel re-checks `U·A·V = D`, `U·Uinv = 1`, `V·Vinv = 1`, `D` diagonal on the
data that is put into the statement.

No Mathlib, no proofs: total functions on `String`/`Array` returning `Except String _`.

## File format (same as `scripts/export_snf.py`, whose checks are reproduced)

```
<token> n=<digits>; <free text>        -- title line, starts a block
A (m x n)                              -- header, then exactly m lines of n whitespace-separated integers
U (m x m)   V (n x n)   D (m x n)      -- required
Uinv (m x m)  Vinv (n x n)             -- optional: if absent they are computed here (exact, rational Gauss–Jordan)
```
A file may contain several blocks (`certs/snf_certificates.txt` has `S_3` and `S_4`).  Errors carry the line number.
Blank lines, unknown lines, duplicate matrices, missing required matrices, wrong header sizes, short or long rows,
non-integer entries, and shapes that are not `A: m×n, U: m×m, V: n×n, D: m×n` are all errors.
-/

namespace SNFCert.Cert

/-- A dense integer matrix as rows. -/
abbrev DMat := Array (Array Int)

/-- A sparse row: `(column, value)` pairs, columns strictly increasing, values nonzero. -/
abbrev SRowA := Array (Nat × Int)

/-- A sparse matrix. -/
abbrev SMatA := Array SRowA

/-- One block of a certificate file: title and the matrices in file order, each with its header line number. -/
structure Block where
  title : String
  line : Nat
  mats : Array (String × Nat × DMat)
  /-- the declared `(rows, cols)` of each matrix, in file order (needed for `0 × n` / `m × 0`, where the rows do not carry `n`) -/
  dims : Array (String × Nat × Nat) := #[]
deriving Inhabited

/-- The dense data of a block after shape validation and filling in `Uinv`/`Vinv`. -/
structure Data where
  title : String
  m : Nat
  n : Nat
  A : DMat
  U : DMat
  V : DMat
  D : DMat
  Uinv : DMat
  Vinv : DMat
  /-- `true` if `Uinv`/`Vinv` were computed here rather than read. -/
  invComputed : Bool := false

def matNames : List String := ["A", "U", "V", "D", "Uinv", "Vinv"]

/-! ## Lines and headers -/

/-- Split on `'\n'`, drop a `'\r'` at the end of a line and the empty string produced by a final newline. -/
def splitLines (s : String) : Array String :=
  let ls := (s.splitOn "\n").toArray.map fun l => if l.endsWith "\r" then l.dropEnd 1 |>.toString else l
  if ls.size > 0 && ls.back! == "" then ls.pop else ls

private def isNatStr (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- `"A (10 x 7)"` ↦ `("A", 10, 7)`; `none` if the line is not a matrix header. -/
def parseHeader (ln : String) : Option (String × Nat × Nat) :=
  match ln.splitOn " " with
  | [name, r, "x", c] =>
    if matNames.contains name && r.startsWith "(" && c.endsWith ")" then
      let r := (r.drop 1).toString
      let c := (c.dropEnd 1).toString
      if isNatStr r && isNatStr c then some (name, r.toNat!, c.toNat!) else none
    else none
  | _ => none

/-- A title line looks like `<token> n=<digits>; …` (as in `export_snf.py`). -/
def isTitle (ln : String) : Bool :=
  match ln.splitOn " " with
  | t :: n :: _ =>
    !t.isEmpty && n.startsWith "n=" && n.endsWith ";" && isNatStr ((n.drop 2).dropEnd 1).toString
  | _ => false

/-- One matrix row: whitespace-separated integers. -/
def parseRow (ln : String) : Option (Array Int) :=
  let toks := (ln.split Char.isWhitespace).toList.filter (fun t => !t.isEmpty)
  toks.foldlM (fun acc t => (t.toString.toInt?).map acc.push) #[]

/-! ## Blocks -/

/-- `some line` if the line is a version line `CERT …` (first token exactly `CERT`); legacy titles are `<token> n=<k>; …`. -/
def versionLine (ln : String) : Option String :=
  if (ln.splitOn " ").head? == some "CERT" then some ln.trimAscii.toString else none

/-- Parse a whole file into blocks (no cross-matrix validation yet; see `Block.toData`).
A first line `CERT 1` is skipped (the version line of `docs/spec/formats.md`); any other `CERT …` line is an error. -/
def parseBlocks (s : String) : Except String (Array Block) := do
  let lines := splitLines s
  if lines.isEmpty then throw "empty certificate file"
  let mut blocks : Array Block := #[]
  let mut i := 0
  -- `CERT 1` version line (docs/spec/formats.md); files without it are the legacy format
  match versionLine lines[0]! with
  | some "CERT 1" => i := 1
  | some other => throw s!"line 1: unsupported certificate version `{other}` (this reader knows `CERT 1` and the legacy header-less format)"
  | none => pure ()
  while i < lines.size do
    let ln := lines[i]!
    match parseHeader ln with
    | some (name, r, c) =>
      if blocks.isEmpty then
        throw s!"line {i+1}: matrix header `{ln}` before any title line (`<name> n=<k>; …`)"
      let b := blocks.back!
      if b.mats.any (·.1 == name) then
        throw s!"line {i+1}: duplicate matrix `{name}` in block `{b.title}`"
      if i + 1 + r > lines.size then
        throw s!"line {i+1}: block `{b.title}`: matrix {name} has fewer than {r} rows (file ends at line {lines.size})"
      let mut rows : DMat := Array.mkEmpty r
      for k in [0:r] do
        let l2 := lines[i + 1 + k]!
        match parseRow l2 with
        | none => throw s!"line {i+2+k}: matrix {name}, row {k}: not a list of integers: `{l2.take 60}`"
        | some row =>
          if row.size != c then
            throw s!"line {i+2+k}: matrix {name}, row {k}: has {row.size} entries, header `{ln}` says {c}"
          rows := rows.push row
      blocks := blocks.pop.push { b with mats := b.mats.push (name, i + 1, rows), dims := b.dims.push (name, r, c) }
      i := i + 1 + r
    | none =>
      if isTitle ln then
        blocks := blocks.push { title := ln.trimAscii.toString, line := i + 1, mats := #[] }
        i := i + 1
      else if ln.trimAscii.isEmpty then
        throw s!"line {i+1}: unexpected blank line (blank lines are not allowed between or inside blocks)"
      else if (parseRow ln).isSome then
        throw s!"line {i+1}: unexpected row of integers `{ln.take 40}…` after a complete matrix (a header says fewer rows than the file has?)"
      else
        throw s!"line {i+1}: unexpected line (neither a title `<name> n=<k>; …` nor a matrix header `A (m x n)`): `{ln.take 60}`"
  return blocks

private def Block.get? (b : Block) (k : String) : Option DMat :=
  (b.mats.find? (·.1 == k)).map (·.2.2)

/-! ## Exact inverse of an integer matrix (only used when `Uinv`/`Vinv` are missing; untrusted) -/

/-- Gauss–Jordan over `ℚ`; `none` if singular or if the inverse is not integral. -/
def intInverse? (M : DMat) : Option DMat := Id.run do
  let n := M.size
  let mut a : Array (Array Rat) :=
    (Array.range n).map fun i => ((Array.range n).map fun j => ((M[i]!)[j]! : Int) |> fun (z : Int) => (z : Rat)) ++
      ((Array.range n).map fun j => if i == j then (1 : Rat) else 0)
  for c in [0:n] do
    let mut piv? : Option Nat := none
    for r in [c:n] do
      if piv?.isNone && a[r]![c]! != 0 then piv? := some r
    let some p := piv? | return none
    a := a.swapIfInBounds c p
    let piv := a[c]![c]!
    a := a.modify c (·.map (· / piv))
    for r in [0:n] do
      if r != c && a[r]![c]! != 0 then
        let f := a[r]![c]!
        let rowc := a[c]!
        a := a.modify r fun row => (row.zip rowc).map fun (x, y) => x - f * y
  let mut out : DMat := #[]
  for i in [0:n] do
    let mut row : Array Int := #[]
    for j in [0:n] do
      let q := a[i]![n + j]!
      if q.den != 1 then return none
      row := row.push q.num
    out := out.push row
  return some out

/-! ## From blocks to validated data -/

def Block.toData (b : Block) : Except String Data := do
  let t := s!"block `{b.title}` (line {b.line})"
  for (nm, ln, _) in b.mats do
    unless matNames.contains nm do throw s!"{t}: line {ln}: unknown matrix `{nm}`"
  let some A := b.get? "A" | throw s!"{t}: missing matrix A"
  let some U := b.get? "U" | throw s!"{t}: missing matrix U"
  let some V := b.get? "V" | throw s!"{t}: missing matrix V"
  let some D := b.get? "D" | throw s!"{t}: missing matrix D"
  -- shapes come from the headers (rows have been checked against them), so `0 × n` and `m × 0` are fine
  let dim (k : String) : Nat × Nat := ((b.dims.find? (·.1 == k)).map fun (_, r, c) => (r, c)).getD (0, 0)
  let (m, n) := dim "A"
  let shape (k : String) (_M : DMat) := dim k
  unless shape "U" U == (m, m) do throw s!"{t}: U is {(shape "U" U).1} x {(shape "U" U).2}, expected {m} x {m} (A is {m} x {n})"
  unless shape "V" V == (n, n) do throw s!"{t}: V is {(shape "V" V).1} x {(shape "V" V).2}, expected {n} x {n} (A is {m} x {n})"
  unless shape "D" D == (m, n) do throw s!"{t}: D is {(shape "D" D).1} x {(shape "D" D).2}, expected {m} x {n} (A is {m} x {n})"
  let mut computed := false
  let mut Ui := b.get? "Uinv"
  let mut Vi := b.get? "Vinv"
  if let some X := Ui then
    unless shape "Uinv" X == (m, m) do throw s!"{t}: Uinv is {(shape "Uinv" X).1} x {(shape "Uinv" X).2}, expected {m} x {m}"
  if let some X := Vi then
    unless shape "Vinv" X == (n, n) do throw s!"{t}: Vinv is {(shape "Vinv" X).1} x {(shape "Vinv" X).2}, expected {n} x {n}"
  if Ui.isNone then
    Ui := intInverse? U
    if Ui.isNone then throw s!"{t}: Uinv absent and U is not invertible over ℤ"
    computed := true
  if Vi.isNone then
    Vi := intInverse? V
    if Vi.isNone then throw s!"{t}: Vinv absent and V is not invertible over ℤ"
    computed := true
  return { title := b.title, m, n, A, U, V, D, Uinv := Ui.get!, Vinv := Vi.get!, invComputed := computed }

/-- Parse a file and select one block: `sel = none` requires a single block; `some (.inl i)` the `i`-th (0-based);
`some (.inr t)` the (unique) block whose title starts with `t`.  Also returns the titles of the blocks that were
**not** selected: in the legacy multi-block format they are parsed (syntax, header sizes) but their matrices are never
checked (policy of `docs/spec/formats.md`; the command reports them with an info message). -/
def parseCertInfo (s : String) (sel : Option (Nat ⊕ String) := none) : Except String (Data × Array String) := do
  let bs ← parseBlocks s
  if bs.isEmpty then throw "no blocks found"
  -- `CERT 1` is stricter than the legacy format: one certificate, the six matrices in the order A U V D Uinv Vinv
  if (versionLine (splitLines s)[0]!).isSome then
    if bs.size != 1 then throw s!"`CERT 1` files contain exactly one certificate; this one has {bs.size} blocks"
    if (bs[0]!.mats.map (·.1)).toList != matNames then
      throw s!"`CERT 1`: the matrices must be exactly {matNames} in this order; found {(bs[0]!.mats.map (·.1)).toList}"
  let titles := String.intercalate "; " (bs.toList.map (·.title))
  let pick (k : Nat) : Except String (Data × Array String) := do
    let d ← bs[k]!.toData
    let others := ((bs.toList.zipIdx).filter (·.2 != k)).map (·.1.title)
    return (d, others.toArray)
  match sel with
  | none =>
    if bs.size != 1 then
      throw s!"the file has {bs.size} blocks; select one with `block \"<title prefix>\"` or `block <index>`; blocks: {titles}"
    pick 0
  | some (.inl i) =>
    if i < bs.size then pick i
    else throw s!"block index {i} out of range; the file has {bs.size} blocks: {titles}"
  | some (.inr t) =>
    let c := (bs.toList.zipIdx).filter (·.1.title.startsWith t)
    if c.length == 1 then pick c[0]!.2
    else throw s!"{c.length} blocks have a title starting with `{t}` (need exactly one); blocks: {titles}"

/-- `parseCertInfo` without the list of unselected blocks. -/
def parseCert (s : String) (sel : Option (Nat ⊕ String) := none) : Except String Data :=
  (parseCertInfo s sel).map (·.1)

/-! ## Sparse arithmetic (untrusted pre-checks and the intermediate product `T = U·A`) -/

def denseToSparse (M : DMat) : SMatA :=
  M.map fun (row : Array Int) => Id.run do
    let mut r : SRowA := #[]
    for j in [0:row.size] do
      let v : Int := row[j]!
      if v != 0 then r := r.push (j, v)
    return r

/-- Sparse product `X · Y` where `Y` has `ncols` columns (accumulate each row in a dense buffer). -/
def smul (X Y : SMatA) (ncols : Nat) : SMatA :=
  X.map fun row => Id.run do
    let mut acc : Array Int := Array.replicate ncols 0
    for (l, x) in row do
      for (j, y) in Y[l]! do
        acc := acc.modify j (· + x * y)
    let mut r : SRowA := #[]
    for j in [0:ncols] do
      if acc[j]! != 0 then r := r.push (j, acc[j]!)
    return r

def sparseIdentity (k : Nat) : SMatA := (Array.range k).map fun i => #[(i, (1 : Int))]

/-- `D` as a sparse matrix: row `i` is `[(i, dᵢ)]` (or `[]` if `dᵢ = 0` or `i ≥ d.size`). -/
def diagSparse (m : Nat) (d : Array Int) : SMatA :=
  (Array.range m).map fun i => if i < d.size && d[i]! != 0 then #[(i, d[i]!)] else #[]

/-- First position at which two sparse matrices differ (for error messages). -/
def firstDiff (X Y : SMatA) : Option (Nat × Nat × Int × Int) := Id.run do
  for i in [0:max X.size Y.size] do
    let rx := X.getD i #[]
    let ry := Y.getD i #[]
    if rx != ry then
      for (j, v) in rx do
        if (ry.find? (·.1 == j)).map (·.2) != some v then return some (i, j, v, ((ry.find? (·.1 == j)).map (·.2)).getD 0)
      for (j, v) in ry do
        if (rx.find? (·.1 == j)).map (·.2) != some v then return some (i, j, ((rx.find? (·.1 == j)).map (·.2)).getD 0, v)
  return none

/-- The diagonal `d` of `D` (length `min m n`), or the position of an off-diagonal nonzero entry. -/
def Data.diag (c : Data) : Except (Nat × Nat × Int) (Array Int) := do
  for i in [0:c.m] do
    for j in [0:c.n] do
      if i != j && c.D[i]![j]! != 0 then throw (i, j, c.D[i]![j]!)
  return (Array.range (min c.m c.n)).map fun i => c.D[i]![i]!

/-- The invariants that the statement reports (computed from `D`; the kernel re-checks them):
`freeRank` = number of `j < n` with `dⱼ = 0` (`dⱼ := 0` for `j ≥ m`), `torsion` = the `|dⱼ| > 1`, in order. -/
def invariants (n : Nat) (d : Array Int) : Nat × List Nat :=
  let dj (j : Nat) : Int := d.getD j 0
  let free := ((List.range n).filter fun j => dj j == 0).length
  let tors := ((List.range n).filter fun j => 1 < (dj j).natAbs).map fun j => (dj j).natAbs
  (free, tors)

end SNFCert.Cert
