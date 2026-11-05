import Mathlib
import SNFCert.Roadmap.RelBridgeOrd
import SNFCert.PresentedLattice

/-!
# B6c, part 2 — assembly: the abstract relation lattice `relBC true` is the row lattice of the model

For every finite group `G` given by `E : GroupEnum G` and every `n`:

    (relBC true : Submodule ℤ (FreeSym G n)).map (colEquiv E n)  =  rowLattice #symbols (rawRows E.tab n)
                                                                  =  rowSpan (relMatrix #rows #symbols (relationRows E.tab n)).

* `rawRows T n` is the list of rows of `relationRows` **before** `dropTrivialRows` (normalise rows, drop zero rows,
  drop repeated rows); `relationRows T n = dropTrivialRows (rawRows T n)` is `rfl`.
  `dropTrivialRows` does not change the lattice (`rowLattice_dropTrivialRows`, C9/T1), so the third equality is
  `rowSpan_relMatrix_dropTrivialRows`.
* `map_relBC_le` (`⊆`): every generator of `relBC true` — relations (C), (V), (4.1) and (4.2) with `Θ₂` — is a row of the model:
  (C): `relC_bridge`; (V): `V_abs_to_model`; (4.1): `eq_abs_to_model`; (4.2): `B2_abs_to_model_ord` + the `Θ₂` case split `theta_b2_pos/neg`.
* `lattice_le_map` (`⊇`): every raw row is a generator: (C): `relC_bridge`; (V): `V_model_to_abs`; (4.1): `eq_model_to_abs`;
  (4.2): `B2_core` + `theta_b2_pos/neg`; the case split of the rows is `mem_relB2`.
-/

namespace SNFCert.Roadmap.RelBridge

open SNFCert SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SymBridge SNFCert.Roadmap.SubgroupBridge SNFCert.Roadmap.Thm52

/-- **REVIEW:** the rows of `GTab.relationRows` before `dropTrivialRows`: for every symbol `s`, the rows (C), (V), (B2). -/
def rawRows (T : GTab) (n : ℕ) : List SparseRow :=
  (T.symbols n).flatMap fun s =>
    T.relC (T.symbols n) s ++ GTab.relV T.exponent (T.symbols n) s ++ GTab.relB2 T.exponent (T.symbols n) s

theorem relationRows_eq_drop (T : GTab) (n : ℕ) : T.relationRows n = dropTrivialRows (rawRows T n) := rfl

theorem mem_rawRows {T : GTab} {n : ℕ} {r : SparseRow} :
    r ∈ rawRows T n ↔ ∃ s ∈ T.symbols n,
      r ∈ T.relC (T.symbols n) s ∨ r ∈ GTab.relV T.exponent (T.symbols n) s ∨ r ∈ GTab.relB2 T.exponent (T.symbols n) s := by
  simp only [rawRows, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨s, hs, (h | h) | h⟩
    · exact ⟨s, hs, Or.inl h⟩
    · exact ⟨s, hs, Or.inr (Or.inl h)⟩
    · exact ⟨s, hs, Or.inr (Or.inr h)⟩
  · rintro ⟨s, hs, h | h | h⟩
    · exact ⟨s, hs, Or.inl (Or.inl h)⟩
    · exact ⟨s, hs, Or.inl (Or.inr h)⟩
    · exact ⟨s, hs, Or.inr h⟩

section Assembly

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}

/-! ### The (4.2) vector, with the `Θ₂` term -/

/-- (4.2) when some `b_k ∈ ⟨δ⟩`: the abstract generator `t − t₁ − t₂ − Θ₂` is the model's base row. -/
theorem colEquiv_b2_pos {s : SNFCert.BC.Sym} {t t₁ t₂ : Thm52.Sym G n} {b₁ b₂ : G → Circle}
    {rest : Multiset (G → Circle)} {Hb : Subgroup G} (hs : s ∈ E.tab.symbols n) (h : Rel E n s t)
    {i j : ℕ} (hij : i < j) (hj : j < s.β.length)
    (hord : (tc E s.H (s.β.getD i []) = b₁ ∧ tc E s.H (s.β.getD j []) = b₂) ∨
            (tc E s.H (s.β.getD i []) = b₂ ∧ tc E s.H (s.β.getD j []) = b₁))
    (hctx : B2Ctx t t₁ t₂ b₁ b₂ rest Hb)
    (hbase : colEquiv E n (Finsupp.single t 1 - Finsupp.single t₁ 1 - Finsupp.single t₂ 1) =
      rowVec (E.tab.symbols n).length (b2base E.tab.exponent (E.tab.symbols n) s i j))
    (hany : s.β.any (charSpan E.tab.exponent s.H [csub E.tab.exponent (s.β.getD i []) (s.β.getD j [])]).contains = true) :
    colEquiv E n (Finsupp.single t 1 - Finsupp.single t₁ 1 - Finsupp.single t₂ 1 - Thm52.theta true t (b₁ * b₂⁻¹) Hb) =
      rowVec (E.tab.symbols n).length (b2base E.tab.exponent (E.tab.symbols n) s i j) := by
  rw [theta_b2_pos hs h hij hj hord hctx.hHb hany, sub_zero]
  exact hbase

/-- (4.2) when no `b_k ∈ ⟨δ⟩`: the abstract generator `t − t₁ − t₂ − Θ₂` is the model's row `base ++ [(col s₃, −1)]`. -/
theorem colEquiv_b2_neg {s : SNFCert.BC.Sym} {t t₁ t₂ : Thm52.Sym G n} {b₁ b₂ : G → Circle}
    {rest : Multiset (G → Circle)} {Hb : Subgroup G} (hs : s ∈ E.tab.symbols n) (h : Rel E n s t)
    {i j : ℕ} (hij : i < j) (hj : j < s.β.length)
    (hord : (tc E s.H (s.β.getD i []) = b₁ ∧ tc E s.H (s.β.getD j []) = b₂) ∨
            (tc E s.H (s.β.getD i []) = b₂ ∧ tc E s.H (s.β.getD j []) = b₁))
    (hctx : B2Ctx t t₁ t₂ b₁ b₂ rest Hb)
    (hbase : colEquiv E n (Finsupp.single t 1 - Finsupp.single t₁ 1 - Finsupp.single t₂ 1) =
      rowVec (E.tab.symbols n).length (b2base E.tab.exponent (E.tab.symbols n) s i j))
    (hany : s.β.any (charSpan E.tab.exponent s.H [csub E.tab.exponent (s.β.getD i []) (s.β.getD j [])]).contains = false) :
    colEquiv E n (Finsupp.single t 1 - Finsupp.single t₁ 1 - Finsupp.single t₂ 1 - Thm52.theta true t (b₁ * b₂⁻¹) Hb) =
      rowVec (E.tab.symbols n).length
        (b2base E.tab.exponent (E.tab.symbols n) s i j ++
          [(GTab.colOf (E.tab.symbols n) (b2s3 E.tab.exponent s i j), -1)]) := by
  obtain ⟨hm, hth⟩ := theta_b2_neg hs h hij hj hord hctx.hHb hany
  rw [map_sub, hbase, hth, rowVec_append, rowVec_neg_single (colOf_lt E hm), sub_eq_add_neg]

/-! ### `⊆`: generators of `relBC true` are rows of the model -/

theorem mem_lattice_of_row {r : SparseRow} (hr : r ∈ rawRows E.tab n) {v : Fin (E.tab.symbols n).length → ℤ}
    (hv : v = rowVec (E.tab.symbols n).length r) :
    v ∈ rowLattice (E.tab.symbols n).length (rawRows E.tab n) := by
  subst hv
  exact SparseRow.vec_mem_rowLattice hr

theorem rel_gen_mem (x : FreeSym G n) (hx : Thm52.Rel true x) :
    colEquiv E n x ∈ rowLattice (E.tab.symbols n).length (rawRows E.tab n) := by
  cases hx with
  | V t b b' rest hs hb =>
    obtain ⟨s, hsm, -, hrow, hcol⟩ := V_abs_to_model (E := E) hs hb
    exact mem_lattice_of_row (mem_rawRows.mpr ⟨s, hsm, Or.inr (Or.inl hrow)⟩) hcol
  | eq s' s'' b rest hH hY hs hs' =>
    obtain ⟨s, hsm, -, i, j, hij, hj, heq, -, -, hcol⟩ := eq_abs_to_model (E := E) hH hY hs hs'
    exact mem_lattice_of_row (mem_rawRows.mpr ⟨s, hsm, Or.inr (Or.inr
      (mem_relB2.mpr ⟨i, j, hij, hj, Or.inl ⟨heq, rfl⟩⟩))⟩) hcol
  | b2 hctx =>
    obtain ⟨s, hsm, h, i, j, hij, hj, hne, -, -, -, hord, hcol⟩ := B2_abs_to_model_ord (E := E) hctx
    cases hany : s.β.any (charSpan E.tab.exponent s.H
        [csub E.tab.exponent (s.β.getD i []) (s.β.getD j [])]).contains
    · exact mem_lattice_of_row (mem_rawRows.mpr ⟨s, hsm, Or.inr (Or.inr
        (mem_relB2.mpr ⟨i, j, hij, hj, Or.inr ⟨hne, Or.inr ⟨hany, rfl⟩⟩⟩))⟩)
        (colEquiv_b2_neg hsm h hij hj hord hctx hcol hany)
    · exact mem_lattice_of_row (mem_rawRows.mpr ⟨s, hsm, Or.inr (Or.inr
        (mem_relB2.mpr ⟨i, j, hij, hj, Or.inr ⟨hne, Or.inl ⟨hany, rfl⟩⟩⟩))⟩)
        (colEquiv_b2_pos hsm h hij hj hord hctx hcol hany)

theorem conj_gen_mem (γ : G) (t : Thm52.Sym G n) :
    colEquiv E n (Finsupp.single t 1 - Finsupp.single (t.conj γ) 1) ∈
      rowLattice (E.tab.symbols n).length (rawRows E.tab n) := by
  obtain ⟨s, hsm, hrel⟩ := exists_model (E := E) t
  obtain ⟨hm', hrel'⟩ := relC_bridge hsm hrel γ
  refine mem_lattice_of_row (r := [(GTab.colOf (E.tab.symbols n) s, 1),
      (GTab.colOf (E.tab.symbols n) (SNFCert.BC.Sym.conj E.tab (idx E γ) s), -1)])
    (mem_rawRows.mpr ⟨s, hsm, Or.inl ?_⟩) (colEquiv_row2 hsm hm' hrel hrel')
  exact List.mem_map.mpr ⟨idx E γ, idx_mem_elems γ, rfl⟩

/-- **`⊆`.**  Every element of `relBC true` is, under `colEquiv`, in the lattice of the rows of the model. -/
theorem map_relBC_le :
    (relBC true : Submodule ℤ (FreeSym G n)).map (colEquiv E n).toLinearMap ≤
      rowLattice (E.tab.symbols n).length (rawRows E.tab n) := by
  rw [relBC, Submodule.map_sup, sup_le_iff]
  constructor
  · rw [relCore, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact rel_gen_mem x hx
  · rw [relC, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, ⟨g, t, rfl⟩, rfl⟩
    exact conj_gen_mem g t

/-! ### `⊇`: rows of the model are generators of `relBC true` -/

theorem mem_map_of {x : FreeSym G n} (hx : x ∈ (relBC true : Submodule ℤ (FreeSym G n))) {r : SparseRow}
    (h : colEquiv E n x = rowVec (E.tab.symbols n).length r) :
    r.vec (E.tab.symbols n).length ∈ (relBC true : Submodule ℤ (FreeSym G n)).map (colEquiv E n).toLinearMap :=
  ⟨x, hx, h⟩

theorem hord_of_ctx {s : SNFCert.BC.Sym} {i j : ℕ} (hi : i < s.β.length) (hj : j < s.β.length) :
    (tc E s.H (s.β.getD i []) = tc E s.H s.β[i] ∧ tc E s.H (s.β.getD j []) = tc E s.H s.β[j]) ∨
    (tc E s.H (s.β.getD i []) = tc E s.H s.β[j] ∧ tc E s.H (s.β.getD j []) = tc E s.H s.β[i]) :=
  Or.inl ⟨by rw [List.getD_eq_getElem _ _ hi], by rw [List.getD_eq_getElem _ _ hj]⟩

theorem row_mem_map {r : SparseRow} (hr : r ∈ rawRows E.tab n) :
    r.vec (E.tab.symbols n).length ∈
      (relBC true : Submodule ℤ (FreeSym G n)).map (colEquiv E n).toLinearMap := by
  have hcore : ∀ x : FreeSym G n, Thm52.Rel true x → x ∈ (relBC true : Submodule ℤ (FreeSym G n)) :=
    fun x hx => Submodule.mem_sup_left (Rel.mem hx)
  obtain ⟨s, hs, hC | hV | hB⟩ := mem_rawRows.mp hr
  · -- (C)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hC
    obtain ⟨t, ht⟩ := exists_rel hs
    obtain ⟨γ, rfl⟩ := exists_idx_of_mem_elems (E := E) hg
    obtain ⟨hm', ht'⟩ := relC_bridge hs ht γ
    exact mem_map_of (Submodule.mem_sup_right (relC_mem γ t)) (colEquiv_row2 hs hm' ht ht')
  · -- (V)
    obtain ⟨t, ht⟩ := exists_rel hs
    obtain ⟨hrel, hcol⟩ := V_model_to_abs hs ht hV
    exact mem_map_of (hcore _ hrel) hcol
  · -- (B2)
    obtain ⟨t, ht⟩ := exists_rel hs
    obtain ⟨i, j, hij, hj, heq | ⟨hne, hpos | hneg⟩⟩ := mem_relB2.mp hB
    · -- (4.1)
      obtain ⟨t', -, -, hrel, hcol⟩ := eq_model_to_abs hs ht hij hj heq.1
      rw [heq.2]
      exact mem_map_of (hcore _ (hrel true)) hcol
    · -- (4.2), some b_k ∈ ⟨δ⟩
      obtain ⟨R, t₁, t₂, Hb, -, -, -, -, -, hctx, hcol⟩ := B2_core hs ht hij hj hne
      have hi : i < s.β.length := by omega
      have hord := hord_of_ctx (E := E) (s := s) hi hj
      rw [hpos.2]
      exact mem_map_of (hcore _ (Thm52.Rel.b2 hctx))
        (colEquiv_b2_pos hs ht hij hj hord hctx hcol hpos.1)
    · -- (4.2), no b_k ∈ ⟨δ⟩
      obtain ⟨R, t₁, t₂, Hb, -, -, -, -, -, hctx, hcol⟩ := B2_core hs ht hij hj hne
      have hi : i < s.β.length := by omega
      have hord := hord_of_ctx (E := E) (s := s) hi hj
      rw [hneg.2]
      exact mem_map_of (hcore _ (Thm52.Rel.b2 hctx))
        (colEquiv_b2_neg hs ht hij hj hord hctx hcol hneg.1)

/-- **`⊇`.** -/
theorem lattice_le_map :
    rowLattice (E.tab.symbols n).length (rawRows E.tab n) ≤
      (relBC true : Submodule ℤ (FreeSym G n)).map (colEquiv E n).toLinearMap := by
  rw [rowLattice_le_iff]
  exact fun r hr => row_mem_map hr

/-- **REVIEW (main statement of the general bridge, lattice form).**  Under the column identification `colEquiv`
(abstract symbol ↦ position of its model partner in `E.tab.symbols n`), R7's relation lattice `relBC true` of `BC_n(G)`
— relations (C), (V), (4.1), (4.2) with `Θ₂` — is exactly the lattice spanned by the rows of the model (before cleaning). -/
theorem map_relBC_eq_rowLattice :
    (relBC true : Submodule ℤ (FreeSym G n)).map (colEquiv E n).toLinearMap =
      rowLattice (E.tab.symbols n).length (rawRows E.tab n) :=
  le_antisymm map_relBC_le lattice_le_map

/-- **REVIEW (main statement of the general bridge, matrix form).**  The same lattice is the row span of the model's
relation matrix `relMatrix #rows #symbols (relationRows)` (the matrix whose Smith form is certified by the data files). -/
theorem map_relBC_eq_rowSpan :
    (relBC true : Submodule ℤ (FreeSym G n)).map (colEquiv E n).toLinearMap =
      rowSpan (relMatrix (E.tab.relationRows n).length (E.tab.symbols n).length (E.tab.relationRows n)) := by
  rw [map_relBC_eq_rowLattice, relationRows_eq_drop, rowSpan_relMatrix_dropTrivialRows]

end Assembly

end SNFCert.Roadmap.RelBridge

#print axioms SNFCert.Roadmap.RelBridge.map_relBC_eq_rowLattice
#print axioms SNFCert.Roadmap.RelBridge.map_relBC_eq_rowSpan
