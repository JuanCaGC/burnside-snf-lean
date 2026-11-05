import SNFCert.PresentedLattice
import SNFCert.BC.Model

/-!
# `BCModel` with the raw relations (task C9, T1)

`relationRows` is `dropTrivialRows` applied to the *raw* list of relations
`syms.flatMap (relC ++ relV ++ relB2)`.  By `rowLattice_dropTrivialRows` the cleaning does not change
the relation lattice, hence the presented group.  So `BCModel n E` is the group defined by the raw,
unnormalised, non-de-duplicated relations.
-/

namespace SNFCert.BC

open SNFCert

namespace GTab

/-- The raw relations of `BC_n(G)`: for every symbol its (C) rows (all `g`), its (V) row and its
(B2) rows, *before* normalisation, removal of zero rows and removal of repeated rows. -/
def rawRows (T : GTab) (n : ℕ) : List SparseRow :=
  let syms := T.symbols n
  let D := T.exponent
  syms.flatMap fun s => T.relC syms s ++ relV D syms s ++ relB2 D syms s

/-- `relationRows` is exactly the cleaning of the raw rows (by definition). -/
theorem relationRows_eq_dropTrivialRows (T : GTab) (n : ℕ) :
    T.relationRows n = dropTrivialRows (T.rawRows n) := rfl

/-- The cleaning does not change the lattice of relations. -/
theorem rowLattice_relationRows (T : GTab) (n : ℕ) :
    rowLattice (T.symbols n).length (T.relationRows n) =
      rowLattice (T.symbols n).length (T.rawRows n) := by
  rw [relationRows_eq_dropTrivialRows, rowLattice_dropTrivialRows]

end GTab

/-- **T1 (corollary).** `BCModel n E` is isomorphic to the group presented by the *raw* relations:
`ℤ^{#symbols}` modulo the rows `syms.flatMap (relC ++ relV ++ relB2)` with no normalisation and no
removal of zero or repeated rows. -/
def BCModel.equivRaw (n : ℕ) {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) :
    BCModel n E ≃+ PresentedGroup (E.tab.rawRows n).length (E.tab.symbols n).length (E.tab.rawRows n) :=
  PresentedGroup.equivDropTrivialRows (E.tab.symbols n).length (E.tab.rawRows n)

theorem BCModel.nonempty_equivRaw (n : ℕ) {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) :
    Nonempty (BCModel n E ≃+
      PresentedGroup (E.tab.rawRows n).length (E.tab.symbols n).length (E.tab.rawRows n)) :=
  ⟨BCModel.equivRaw n E⟩

end SNFCert.BC
