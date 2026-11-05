import SNFCert.Cert.Parse


/-!
# `GROUP 1`: pure parser for group files (Task F4)

**UNTRUSTED glue**, like `Parse.lean`: the output is only used to *build terms* (a `FinGroupTable` literal) that the kernel
then checks (`FinGroupTable.IsGroupTab`, by `decide +kernel`).  A bug here can make a command fail or talk about another
table than the one in the file (visible in the printed statement), never prove a false theorem.

Format (`docs/spec/formats.md`, "group v1"), UTF-8, LF, decimal integers separated by blanks:

```
GROUP 1
order k                       -- k ≥ 1
table                         -- then exactly k rows of k indices in 0..k-1; entry (i,j) is i*j; identity = index 0
permutations d                -- optional: k rows of d images (1-based) = a faithful right action compatible with the table
generators q                  -- optional: ONE line with q 0-based element indices (empty line if q = 0)
label NAME                    -- optional: [A-Za-z][A-Za-z0-9_]*
```

The Lean model `BCModel` only uses the *table* (and the order of the elements = the order of the rows).  `permutations`
and `generators` are checked for syntax and consistency (so that a file that Julia also reads is read identically here) but
are not part of the statement: relation (C) of the Lean model ranges over **all** elements (`docs/spec/bc_definition.md`).
-/

namespace SNFCert.Cert

/-- The data of a `GROUP 1` file. -/
structure GroupFile where
  order : Nat
  table : Array (Array Nat)
  perms : Option (Array (Array Nat)) := none
  gens : Option (Array Nat) := none
  label : String := "G"
deriving Inhabited

private def natsOf (ln : String) : Option (Array Nat) :=
  let toks := (ln.split Char.isWhitespace).toList.filter (fun t => !t.isEmpty)
  toks.foldlM (fun acc t => (t.toString.toNat?).map acc.push) #[]

private def isLabel (s : String) : Bool :=
  match s.toList with
  | c :: cs => c.isAlpha && c.toNat < 128 && cs.all fun d => (d.isAlphanum && d.toNat < 128) || d == '_'
  | [] => false

/-- Parse a `GROUP 1` file (syntax and the consistency of the optional sections; group axioms are `diagnose`). -/
def parseGroup (s : String) : Except String GroupFile := do
  let lines := splitLines s
  let mut p := 0
  let some l0 := lines[0]? | throw "empty group file"
  if l0 != "GROUP 1" then
    if l0.startsWith "GROUP" then throw s!"line 1: unsupported group-file version `{l0}` (this reader knows `GROUP 1`)"
    else throw s!"line 1: expected `GROUP 1`, found `{l0.take 40}`"
  p := 1
  -- order
  let some lo := lines[p]? | throw "truncated group file: missing `order k` (file ends at line 1)"
  let k ← match lo.splitOn " " with
    | ["order", t] =>
      match t.toNat? with
      | some k => if k ≥ 1 then pure k else throw s!"line {p+1}: order must be ≥ 1"
      | none => throw s!"line {p+1}: `{lo.take 40}`: order is not a natural number"
    | _ => throw s!"line {p+1}: expected `order k`, found `{lo.take 40}`"
  p := p + 1
  match lines[p]? with
  | some "table" => p := p + 1
  | some other => throw s!"line {p+1}: expected `table`, found `{other.take 40}`"
  | none => throw s!"truncated group file: missing `table` (file ends at line {lines.size})"
  -- table
  let mut table : Array (Array Nat) := #[]
  for i in [0:k] do
    let some l := lines[p]? | throw s!"truncated group file: the table has {i} rows, `order {k}` requires {k} (file ends at line {lines.size})"
    let some row := natsOf l | throw s!"line {p+1}: table row {i}: not a list of natural numbers: `{l.take 60}`"
    if row.size != k then throw s!"line {p+1}: table row {i} has {row.size} entries, `order {k}` requires {k}"
    for (x, j) in row.toList.zipIdx do
      if x ≥ k then throw s!"line {p+1}: table entry ({i},{j}) = {x} is out of range 0..{k-1}"
    table := table.push row
    p := p + 1
  -- optional sections, canonical order: permutations, generators, label
  let mut perms : Option (Array (Array Nat)) := none
  let mut gens : Option (Array Nat) := none
  let mut label := "G"
  if let some l := lines[p]? then
    if l.startsWith "permutations" then
      let d ← match l.splitOn " " with
        | ["permutations", t] =>
          match t.toNat? with
          | some d => if d ≥ 1 then pure d else throw s!"line {p+1}: permutation degree must be ≥ 1"
          | none => throw s!"line {p+1}: `{l.take 40}`: degree is not a natural number"
        | _ => throw s!"line {p+1}: expected `permutations d`, found `{l.take 40}`"
      p := p + 1
      let mut ps : Array (Array Nat) := #[]
      for i in [0:k] do
        let some l := lines[p]? | throw s!"truncated group file: {i} permutation rows, {k} required"
        let some row := natsOf l | throw s!"line {p+1}: permutation {i}: not a list of natural numbers"
        if row.size != d then throw s!"line {p+1}: permutation {i} has {row.size} entries, degree is {d}"
        if row.qsort (· < ·) != (Array.range d).map (· + 1) then
          throw s!"line {p+1}: permutation {i} is not a permutation of 1..{d} (values are 1-based)"
        ps := ps.push row
        p := p + 1
      -- distinct, and compatible with the table: images[a*b][x] = images[b][images[a][x]]  (right action)
      for a in [0:k] do
        for b in [0:a] do
          if ps[a]! == ps[b]! then throw s!"permutations {b} and {a} are equal (the action must be faithful)"
      for a in [0:k] do
        for b in [0:k] do
          let ab := table[a]![b]!
          for x in [0:d] do
            if ps[ab]![x]! != ps[b]![ps[a]![x]! - 1]! then
              throw s!"the permutations do not respect the table: image of point {x+1} under elements {a}*{b} (= element {ab}) differs from applying {a} then {b}"
      perms := some ps
  if let some l := lines[p]? then
    if l.startsWith "generators" then
      let q ← match l.splitOn " " with
        | ["generators", t] =>
          match t.toNat? with
          | some q => pure q
          | none => throw s!"line {p+1}: `{l.take 40}`: number of generators is not a natural number"
        | _ => throw s!"line {p+1}: expected `generators q`, found `{l.take 40}`"
      p := p + 1
      let gl := lines[p]?.getD ""
      let some g := natsOf gl | throw s!"line {p+1}: generators: not a list of natural numbers"
      if g.size != q then throw s!"line {p+1}: `generators {q}` but the line has {g.size} indices"
      for x in g do
        if x ≥ k then throw s!"line {p+1}: generator {x} is out of range 0..{k-1}"
      -- they generate the group: closure of {0} under right multiplication by the generators
      let mut seen : Array Bool := (Array.replicate k false).set! 0 true
      let mut todo : Array Nat := #[0]
      while !todo.isEmpty do
        let x := todo.back!
        todo := todo.pop
        for y in g do
          let z := table[x]![y]!
          if !seen[z]! then
            seen := seen.set! z true
            todo := todo.push z
      if seen.any (!·) then throw s!"line {p+1}: the listed generators do not generate the whole group"
      gens := some g
      p := if p < lines.size then p + 1 else p
  if let some l := lines[p]? then
    if l.startsWith "label" then
      match l.splitOn " " with
      | ["label", t] =>
        if isLabel t then label := t else throw s!"line {p+1}: invalid label `{t.take 40}` (expected [A-Za-z][A-Za-z0-9_]*)"
      | _ => throw s!"line {p+1}: expected `label NAME`, found `{l.take 40}`"
      p := p + 1
  if let some l := lines[p]? then
    throw s!"line {p+1}: unexpected line `{l.take 40}` (after the optional sections `permutations`, `generators`, `label`, in this order, nothing may follow)"
  return { order := k, table, perms, gens, label }

/-- Untrusted diagnosis of the group axioms with readable messages (the kernel re-decides `IsGroupTab`).
Identity is index `0` (format rule). `none` = looks like a group. -/
def GroupFile.diagnose (g : GroupFile) : Option String := Id.run do
  let k := g.order
  for x in [0:k] do
    if g.table[0]![x]! != x then
      return some s!"element 0 is not a left identity: 0*{x} = {g.table[0]![x]!} (the format requires the identity to be element 0)"
    if g.table[x]![0]! != x then
      return some s!"element 0 is not a right identity: {x}*0 = {g.table[x]![0]!}"
  for a in [0:k] do
    if !(g.table[a]!).contains 0 then
      return some s!"element {a} has no right inverse (row {a} does not contain the identity 0)"
    if !((Array.range k).any fun y => g.table[y]![a]! == 0) then
      return some s!"element {a} has no left inverse (column {a} does not contain the identity 0)"
  for a in [0:k] do
    for b in [0:k] do
      let ab := g.table[a]![b]!
      for c in [0:k] do
        if g.table[ab]![c]! != g.table[a]![g.table[b]![c]!]! then
          return some s!"the table is not associative: ({a}*{b})*{c} = {g.table[ab]![c]!} but {a}*({b}*{c}) = {g.table[a]![g.table[b]![c]!]!}"
  return none

end SNFCert.Cert
