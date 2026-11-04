import SNFCert.BC.Model

/-!
# Text export of the model (task C2, Steps C and D)

* `symbolLines` prints the symbols in the oracle format of `docs/spec/bc_definition.md` §3
  (`H=<perm,…> | Y=<perm,…> | B=<table,…>`), so that `scripts/compare_symbols.py` can compare them with
  `certs/oracle/*.txt` produced by the independent Julia implementation.
* `relationText` prints the relation matrix (dense, one row per line) for the untrusted SNF producer
  `scripts/snf_py.py`.

These printers are *untrusted*: they only feed external tools and tests.
-/

namespace SNFCert.BC

open SNFCert

/-- Space separated numbers. -/
def spaced (l : List ℕ) : String := " ".intercalate (l.map toString)

/-- One symbol in the oracle format; `labels[i]` is the 1-based image list of the element `i`. -/
def symLine (labels : List (List ℕ)) (s : Sym) : String :=
  let el (i : ℕ) := spaced (labels.getD i [])
  s!"H={",".intercalate (s.H.map el)} | Y={",".intercalate (s.Y.map el)} | B={",".intercalate (s.β.map spaced)}"

/-- The header + symbols, in the oracle file format (without the sorting done by `sort`). -/
def symbolLines (T : GTab) (n : ℕ) (labels : List (List ℕ)) : List String :=
  (T.symbols n).map (symLine labels)

/-- Are the labels strictly increasing for the lexicographic order (so that "sorted by index" means
"sorted by image list" as in the oracle)? -/
def labelsSorted (labels : List (List ℕ)) : Bool :=
  match labels with
  | [] => true
  | _ :: t => (labels.zip t).all fun p => lexLt p.1 p.2

/-- Relation matrix as text: first line `m n`, then `m` lines of `n` integers. -/
def relationText (T : GTab) (n : ℕ) : String :=
  let rows := T.relationRows n
  let ncols := (T.symbols n).length
  let body := rows.map fun r => " ".intercalate ((r.dense ncols).map toString)
  "\n".intercalate (s!"{rows.length} {ncols}" :: body)

end SNFCert.BC
