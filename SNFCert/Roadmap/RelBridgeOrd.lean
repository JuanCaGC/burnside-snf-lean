import Mathlib
import SNFCert.Roadmap.RelBridgeB2b
import SNFCert.Roadmap.RelBridgeTheta
import SNFCert.Roadmap.RelBridgeC

/-!
# B6c, part 1 — the pieces the assembly needs on top of B6b

1. `rowVec_append`, `rowVec_neg_single`: sparse rows as vectors, for the `Θ₂` row `base ++ [(col s3, -1)]`.
2. `B2_abs_to_model_ord`: **B6b-1's `B2_abs_to_model` with one more conclusion** — which character of the abstract instance
   `B2Ctx t' t₁' t₂' b₁ b₂ rest Hb` sits at which position: `tc β[i] = b₁ ∧ tc β[j] = b₂` or swapped.  (B6b-1's statement only
   says that `s1, s2` correspond to `t₁', t₂'` in some order; the `Θ₂` term needs `δ = b_i − b_j` against `b₁ * b₂⁻¹`.)
   The proof is B6b-1's, line for line, plus the new `ord` conjunct.  `B2_abs_to_model` itself is untouched.
3. `theta_b2_pos`, `theta_b2_neg`: **the `Θ₂` term of an abstract (B2) instance versus the model's rows.**  For the model symbol `s ↔ t`
   and positions `i < j`: if `s.β.any (charSpan D H [δ]).contains` then `theta true t (b₁ * b₂⁻¹) Hb = 0` (the model row is `base`);
   otherwise `colEquiv (theta …) = rowVec [(col s3, 1)]` (the model row is `base ++ [(col s3, -1)]`).  Here `δ = csub bi bj` and
   `(b₁, b₂)` is `(tc bi, tc bj)` or `(tc bj, tc bi)`: the abstract `δ` may be `δ⁻¹` of the model's, `Hb` and the cyclic group agree.
-/

namespace SNFCert.Roadmap.RelBridge

open SNFCert SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SymBridge SNFCert.Roadmap.SubgroupBridge SNFCert.Roadmap.Thm52

section Rows

theorem coeff_append (r r' : SparseRow) (j : ℕ) : SparseRow.coeff (r ++ r') j = SparseRow.coeff r j + SparseRow.coeff r' j := by
  simp [SparseRow.coeff, List.map_append, List.sum_append]

theorem rowVec_append (N : ℕ) (r r' : SparseRow) : rowVec N (r ++ r') = rowVec N r + rowVec N r' := by
  funext j; simp [rowVec, coeff_append]

theorem rowVec_neg_single {N c : ℕ} (hc : c < N) :
    rowVec N [(c, -1)] = - rowVec N [(c, 1)] := by
  rw [rowVec_one hc, rowVec_cons hc, rowVec_nil, add_zero, Pi.single_neg]

end Rows

section B2ord

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}

/-- **REVIEW (B2 abstract → model, with the order of the two characters).**  As `B2_abs_to_model`, plus: the characters `b₁, b₂` of the
abstract instance are `tc` of the entries at the positions `i < j` found, in this order or in the swapped one. -/
theorem B2_abs_to_model_ord {t' t₁' t₂' : Thm52.Sym G n} {b₁ b₂ : G → Circle} {rest : Multiset (G → Circle)}
    {Hb : Subgroup G} (hctx : B2Ctx t' t₁' t₂' b₁ b₂ rest Hb) :
    ∃ (s : SNFCert.BC.Sym) (_ : s ∈ E.tab.symbols n), Rel E n s t' ∧
      ∃ (i j : ℕ) (_ : i < j) (_ : j < s.β.length), s.β.getD i [] ≠ s.β.getD j [] ∧
        b2s1 E.tab.exponent s i j ∈ E.tab.symbols n ∧ b2s2 E.tab.exponent s i j ∈ E.tab.symbols n ∧
        ((Rel E n (b2s1 E.tab.exponent s i j) t₁' ∧ Rel E n (b2s2 E.tab.exponent s i j) t₂') ∨
         (Rel E n (b2s1 E.tab.exponent s i j) t₂' ∧ Rel E n (b2s2 E.tab.exponent s i j) t₁')) ∧
        ((tc E s.H (s.β.getD i []) = b₁ ∧ tc E s.H (s.β.getD j []) = b₂) ∨
         (tc E s.H (s.β.getD i []) = b₂ ∧ tc E s.H (s.β.getD j []) = b₁)) ∧
        colEquiv E n (Finsupp.single t' 1 - Finsupp.single t₁' 1 - Finsupp.single t₂' 1) =
          rowVec (E.tab.symbols n).length (b2base E.tab.exponent (E.tab.symbols n) s i j) := by
  have hs := (modelSym E n t').2
  have h := modelSym_rel E t'
  set s := (modelSym E n t').1 with hsdef
  have hβ : ((s.β.map (tc E s.H) : List (G → Circle)) : Multiset (G → Circle)) = b₁ ::ₘ b₂ ::ₘ rest :=
    h.2.2.symm.trans hctx.hs
  obtain ⟨a, a', R, hperm, ha, ha', hR⟩ := exists_two_of_multiset s.β (tc E s.H) b₁ b₂ rest hβ
  obtain ⟨i, j, hij, hj, hpos⟩ := exists_pos_two hperm
  have hi : i < s.β.length := by omega
  have hne_ab : a ≠ a' := fun e => hctx.hne (by rw [← ha, ← ha', e])
  have hne : s.β.getD i [] ≠ s.β.getD j [] := by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hne_ab
    · rw [h1, h2]; exact hne_ab.symm
  obtain ⟨R₂, t₁, t₂, Hb₂, hR₂, hm1, hm2, hr1, hr2, hctx₂, hrow⟩ := B2_core hs h hij hj hne
  have hRR : R₂.Perm R := by
    rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hR₂.symm.trans hperm
      rw [h1, h2] at this
      exact this.cons_inv.cons_inv
    · have := hR₂.symm.trans hperm
      rw [h1, h2] at this
      exact ((List.Perm.swap a' a R₂).trans this).cons_inv.cons_inv
  have hrest : ((R₂.map (tc E s.H) : List (G → Circle)) : Multiset (G → Circle)) = rest := by
    rw [← hR]; exact Multiset.coe_eq_coe.mpr (hRR.map _)
  refine ⟨s, hs, h, i, j, hij, hj, hne, hm1, hm2, ?_, ?_, ?_⟩
  · rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : tc E s.H s.β[i] = b₁ := by rw [h1]; exact ha
      have e2 : tc E s.H s.β[j] = b₂ := by rw [h2]; exact ha'
      rw [e1, e2, hrest] at hctx₂
      have ht1 : t₁ = t₁' := sym_ext' (hctx₂.hH₁.trans hctx.hH₁.symm) (hctx₂.hY₁.trans hctx.hY₁.symm)
        (hctx₂.hs₁.trans hctx.hs₁.symm)
      have ht2 : t₂ = t₂' := sym_ext' (hctx₂.hH₂.trans hctx.hH₂.symm) (hctx₂.hY₂.trans hctx.hY₂.symm)
        (hctx₂.hs₂.trans hctx.hs₂.symm)
      subst ht1 ht2
      exact Or.inl ⟨hr1, hr2⟩
    · have e1 : tc E s.H s.β[i] = b₂ := by rw [h1]; exact ha'
      have e2 : tc E s.H s.β[j] = b₁ := by rw [h2]; exact ha
      rw [e1, e2, hrest] at hctx₂
      have ht1 : t₁ = t₂' := sym_ext' (hctx₂.hH₁.trans hctx.hH₂.symm) (hctx₂.hY₁.trans hctx.hY₂.symm)
        ((hctx₂.hs₁.trans (Multiset.cons_swap _ _ _)).trans hctx.hs₂.symm)
      have ht2 : t₂ = t₁' := sym_ext' (hctx₂.hH₂.trans hctx.hH₁.symm) (hctx₂.hY₂.trans hctx.hY₁.symm)
        ((hctx₂.hs₂.trans (Multiset.cons_swap _ _ _)).trans hctx.hs₁.symm)
      subst ht1 ht2
      exact Or.inr ⟨hr1, hr2⟩
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact ⟨ha, ha'⟩
    · right; rw [h1, h2]; exact ⟨ha', ha⟩
  · rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : tc E s.H s.β[i] = b₁ := by rw [h1]; exact ha
      have e2 : tc E s.H s.β[j] = b₂ := by rw [h2]; exact ha'
      rw [e1, e2, hrest] at hctx₂
      have ht1 : t₁ = t₁' := sym_ext' (hctx₂.hH₁.trans hctx.hH₁.symm) (hctx₂.hY₁.trans hctx.hY₁.symm)
        (hctx₂.hs₁.trans hctx.hs₁.symm)
      have ht2 : t₂ = t₂' := sym_ext' (hctx₂.hH₂.trans hctx.hH₂.symm) (hctx₂.hY₂.trans hctx.hY₂.symm)
        (hctx₂.hs₂.trans hctx.hs₂.symm)
      subst ht1 ht2
      exact hrow
    · have e1 : tc E s.H s.β[i] = b₂ := by rw [h1]; exact ha'
      have e2 : tc E s.H s.β[j] = b₁ := by rw [h2]; exact ha
      rw [e1, e2, hrest] at hctx₂
      have ht1 : t₁ = t₂' := sym_ext' (hctx₂.hH₁.trans hctx.hH₂.symm) (hctx₂.hY₁.trans hctx.hY₂.symm)
        ((hctx₂.hs₁.trans (Multiset.cons_swap _ _ _)).trans hctx.hs₂.symm)
      have ht2 : t₂ = t₁' := sym_ext' (hctx₂.hH₂.trans hctx.hH₁.symm) (hctx₂.hY₂.trans hctx.hY₁.symm)
        ((hctx₂.hs₂.trans (Multiset.cons_swap _ _ _)).trans hctx.hs₁.symm)
      subst ht1 ht2
      rw [sub_right_comm]
      exact hrow


end B2ord

section ThetaB2

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}

/-- `theta true` only depends on `b₁ * b₂⁻¹` up to inversion: the integer-power condition is symmetric. -/
theorem theta_inv_eq (t : Thm52.Sym G n) (d : G → Circle) (Hb : Subgroup G) :
    Thm52.theta true t d⁻¹ Hb = Thm52.theta true t d Hb := by
  classical
  have hcond : (∃ c ∈ t.β, ∃ m : ℤ, c = d⁻¹ ^ m) ↔ (∃ c ∈ t.β, ∃ m : ℤ, c = d ^ m) := by
    constructor
    · rintro ⟨c, hc, m, hm⟩
      exact ⟨c, hc, -m, by rw [hm, inv_zpow']⟩
    · rintro ⟨c, hc, m, hm⟩
      exact ⟨c, hc, -m, by rw [hm, inv_zpow', neg_neg]⟩
  simp only [Thm52.theta, ite_true]
  simp only [hcond]

/-- **The kernel of the model's `δ` is the abstract `Hb`, and the `Θ₂` terms agree.**  For a model symbol `s ↔ t`, positions `i < j`,
`δ = csub bi bj`: the abstract `theta true t (b₁ * b₂⁻¹) Hb` equals `theta true t (tc δ) (ker δ)` (the object of `theta_row_eq`). -/
theorem theta_b2_kernel {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n) (h : Rel E n s t)
    {i j : ℕ} (hij : i < j) (hj : j < s.β.length) {b₁ b₂ : G → Circle} {Hb : Subgroup G}
    (hord : (tc E s.H (s.β.getD i []) = b₁ ∧ tc E s.H (s.β.getD j []) = b₂) ∨
            (tc E s.H (s.β.getD i []) = b₂ ∧ tc E s.H (s.β.getD j []) = b₁))
    (hHb : ∀ x, x ∈ Hb ↔ x ∈ t.H ∧ b₁ x = b₂ x) :
    ∃ hδ : E.tab.isHom E.tab.exponent s.H (csub E.tab.exponent (s.β.getD i []) (s.β.getD j [])) = true,
      Thm52.theta true t (b₁ * b₂⁻¹) Hb =
        Thm52.theta true t (tc E s.H (csub E.tab.exponent (s.β.getD i []) (s.β.getD j []))) (kerChr h.1 hδ) := by
  have hD := exponent_pos E.tab
  have hi : i < s.β.length := by omega
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hord ⊢
  obtain ⟨hhi, hli⟩ := symbol_isHom hs (List.getElem_mem hi)
  obtain ⟨hhj, hlj⟩ := symbol_isHom hs (List.getElem_mem hj)
  have hδ := isHom_csub hhi hhj
  have htδ := toCircle_csub (E := E) (H := s.H) hD (hli.trans hlj.symm)
  refine ⟨hδ, ?_⟩
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd : tc E s.H (csub E.tab.exponent s.β[i] s.β[j]) = b₁ * b₂⁻¹ := by
      show toCircle E _ _ _ = _
      rw [htδ]; exact congrArg₂ (fun a b => a * b⁻¹) h1 h2
    have hK : Hb = kerChr h.1 hδ := Subgroup.ext fun x => (hHb x).trans (mem_kerChr_of_eq h.1 hδ hd).symm
    rw [hK, hd]
  · have hd : tc E s.H (csub E.tab.exponent s.β[i] s.β[j]) = b₂ * b₁⁻¹ := by
      show toCircle E _ _ _ = _
      rw [htδ]; exact congrArg₂ (fun a b => a * b⁻¹) h1 h2
    have hK : Hb = kerChr h.1 hδ := Subgroup.ext fun x =>
      (((hHb x).trans (and_congr_right fun _ => eq_comm))).trans (mem_kerChr_of_eq h.1 hδ hd).symm
    rw [hK, hd]
    have e : b₂ * b₁⁻¹ = (b₁ * b₂⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
    rw [e, theta_inv_eq]

/-- **`Θ₂`, case "some `b_k ∈ ⟨δ⟩`".**  The abstract `Θ₂` term vanishes exactly when the model's test says so. -/
theorem theta_b2_pos {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n) (h : Rel E n s t)
    {i j : ℕ} (hij : i < j) (hj : j < s.β.length) {b₁ b₂ : G → Circle} {Hb : Subgroup G}
    (hord : (tc E s.H (s.β.getD i []) = b₁ ∧ tc E s.H (s.β.getD j []) = b₂) ∨
            (tc E s.H (s.β.getD i []) = b₂ ∧ tc E s.H (s.β.getD j []) = b₁))
    (hHb : ∀ x, x ∈ Hb ↔ x ∈ t.H ∧ b₁ x = b₂ x)
    (hany : s.β.any (charSpan E.tab.exponent s.H [csub E.tab.exponent (s.β.getD i []) (s.β.getD j [])]).contains = true) :
    Thm52.theta true t (b₁ * b₂⁻¹) Hb = 0 := by
  obtain ⟨hδ, he⟩ := theta_b2_kernel hs h hij hj hord hHb
  rw [he, theta_row_eq hs h hδ, dif_pos hany]

/-- **`Θ₂`, case "no `b_k ∈ ⟨δ⟩`".**  Then `s₃ = b2s3` is a model symbol and the abstract `Θ₂` term is the basis vector of its column. -/
theorem theta_b2_neg {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n) (h : Rel E n s t)
    {i j : ℕ} (hij : i < j) (hj : j < s.β.length) {b₁ b₂ : G → Circle} {Hb : Subgroup G}
    (hord : (tc E s.H (s.β.getD i []) = b₁ ∧ tc E s.H (s.β.getD j []) = b₂) ∨
            (tc E s.H (s.β.getD i []) = b₂ ∧ tc E s.H (s.β.getD j []) = b₁))
    (hHb : ∀ x, x ∈ Hb ↔ x ∈ t.H ∧ b₁ x = b₂ x)
    (hany : s.β.any (charSpan E.tab.exponent s.H [csub E.tab.exponent (s.β.getD i []) (s.β.getD j [])]).contains = false) :
    ∃ hm : b2s3 E.tab.exponent s i j ∈ E.tab.symbols n,
      colEquiv E n (Thm52.theta true t (b₁ * b₂⁻¹) Hb) =
        rowVec (E.tab.symbols n).length [(GTab.colOf (E.tab.symbols n) (b2s3 E.tab.exponent s i j), 1)] := by
  obtain ⟨hδ, he⟩ := theta_b2_kernel hs h hij hj hord hHb
  have hno : ¬ ∃ b ∈ s.β, b ∈ charSpan E.tab.exponent s.H [csub E.tab.exponent (s.β.getD i []) (s.β.getD j [])] := by
    intro hx
    have := (any_iff s _).mpr hx
    rw [hany] at this
    exact Bool.false_ne_true this
  obtain ⟨hm3, hr3⟩ := restrictSym_bridge hs h hδ hno
  have hany' : ¬ (s.β.any (charSpan E.tab.exponent s.H [csub E.tab.exponent (s.β.getD i []) (s.β.getD j [])]).contains) = true := by
    rw [hany]; simp
  have hs3 : b2s3 E.tab.exponent s i j = restrictSym s (csub E.tab.exponent (s.β.getD i []) (s.β.getD j [])) := rfl
  refine ⟨hs3 ▸ hm3, ?_⟩
  rw [he, theta_row_eq hs h hδ, dif_neg hany']
  have hrel := symOfModel_rel hm3
  have h3 : symbolsEquiv E n ⟨restrictSym s _, hm3⟩ = symOfModel hm3 := rfl
  rw [h3, colEquiv_single hm3 hrel, hs3, rowVec_one (colOf_lt E hm3)]

end ThetaB2

end SNFCert.Roadmap.RelBridge

#print axioms SNFCert.Roadmap.RelBridge.B2_abs_to_model_ord
#print axioms SNFCert.Roadmap.RelBridge.theta_b2_pos
#print axioms SNFCert.Roadmap.RelBridge.theta_b2_neg
