import Mathlib
import SNFCert.Roadmap.RelBridgeB2

/-!
# B6b-1, part 4 — relation (B2) of the model (without the `Θ₂` term) against `B2Ctx` / `Rel.eq` of R7

Model side (`SNFCert/BC/Model.lean`, `GTab.relB2`): for positions `i < j` of the sorted list `s.β` with `bi = β[i]`, `bj = β[j]`:
* `bi = bj`: the row `(H,Y,β) − (H,Y,β∖{b_j})` (`eraseAt`), paper (4.1);
* otherwise `δ = bi − bj`, `s1 = (H,Y,sort(β[i ↦ δ]))`, `s2 = (H,Y,sort(β[j ↦ bj − bi]))` and the *base* row `s − s1 − s2`
  (+ the `Θ₂` row `− s3` in the "otherwise" case: **not treated here**, B6b-2).

Abstract side (`Thm52Rel.lean`): `Rel.eq` (4.1) and `Rel.b2` with `B2Ctx`: `s − s₁ − s₂ − Θ₂`.

Results (all PROVED):
* `mem_relB2` : exact description of the rows of `relB2` (so B6b-2 can speak about `base`, `base ++ [(col s3, −1)]`).
* `mem_symbols_of_fields` : the symbols `s1`, `s2`, `s'` the model uses are model symbols (they are in `E.tab.symbols n`).
* `B2_core` + `B2_model_to_abs` : each model base row `[(col s,1),(col s1,−1),(col s2,−1)]` is `colEquiv (single t 1 − single t₁ 1 − single t₂ 1)`
  with `B2Ctx t t₁ t₂ (tc bi) (tc bj) rest H̄`, hence `colEquiv` of (abstract generator + `Θ₂`).
* `B2_abs_to_model` : conversely every `B2Ctx` is of this form for some `i < j` (possibly with `t₁, t₂` swapped).
* `eq_model_to_abs`, `eq_abs_to_model` : the same for (4.1).
-/

namespace SNFCert.Roadmap.RelBridge

open SNFCert SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SymBridge SNFCert.Roadmap.Thm52

/-! ## 1. The rows of `relB2` -/

/-- The symbol `s1 = (H, Y, sort(β[i ↦ bi − bj]))` of (B2). -/
def b2s1 (D : ℕ) (s : SNFCert.BC.Sym) (i j : ℕ) : SNFCert.BC.Sym :=
  { s with β := sortBy lexLt (setAt s.β i (csub D (s.β.getD i []) (s.β.getD j []))) }

/-- The symbol `s2 = (H, Y, sort(β[j ↦ bj − bi]))` of (B2). -/
def b2s2 (D : ℕ) (s : SNFCert.BC.Sym) (i j : ℕ) : SNFCert.BC.Sym :=
  { s with β := sortBy lexLt (setAt s.β j (csub D (s.β.getD j []) (s.β.getD i []))) }

/-- The symbol `s3 = (H̄, Y, β|_{H̄})` of the `Θ₂` term (for B6b-2). -/
def b2s3 (D : ℕ) (s : SNFCert.BC.Sym) (i j : ℕ) : SNFCert.BC.Sym :=
  let δ := csub D (s.β.getD i []) (s.β.getD j [])
  let Hbar := s.H.filter fun x => Chr.val s.H δ x == 0
  { H := Hbar, Y := s.Y, β := sortBy lexLt (s.β.map (GTab.restrictChr s.H Hbar)) }

/-- The base row `s − s1 − s2` of (B2). -/
def b2base (D : ℕ) (syms : List SNFCert.BC.Sym) (s : SNFCert.BC.Sym) (i j : ℕ) : SparseRow :=
  [(GTab.colOf syms s, 1), (GTab.colOf syms (b2s1 D s i j), -1), (GTab.colOf syms (b2s2 D s i j), -1)]

/-- The row `s − (s ∖ {b_j})` of (4.1). -/
def b2eqrow (syms : List SNFCert.BC.Sym) (s : SNFCert.BC.Sym) (j : ℕ) : SparseRow :=
  [(GTab.colOf syms s, 1), (GTab.colOf syms { s with β := eraseAt s.β j }, -1)]

/-- **Exact description of `relB2`.**  A row belongs to `relB2 D syms s` iff for some positions `i < j`:
equal entries and the (4.1) row; or different entries and (if some `b_k ∈ ⟨δ⟩`) the base row, resp. (otherwise) the base row followed by
the `Θ₂` term `−s3`. -/
theorem mem_relB2 {D : ℕ} {syms : List SNFCert.BC.Sym} {s : SNFCert.BC.Sym} {row : SparseRow} :
    row ∈ GTab.relB2 D syms s ↔
      ∃ (i j : ℕ), i < j ∧ j < s.β.length ∧
        ((s.β.getD i [] = s.β.getD j [] ∧ row = b2eqrow syms s j) ∨
         (s.β.getD i [] ≠ s.β.getD j [] ∧
          ((s.β.any (charSpan D s.H [csub D (s.β.getD i []) (s.β.getD j [])]).contains = true ∧
              row = b2base D syms s i j) ∨
           (s.β.any (charSpan D s.H [csub D (s.β.getD i []) (s.β.getD j [])]).contains = false ∧
              row = b2base D syms s i j ++ [(GTab.colOf syms (b2s3 D s i j), -1)])))) := by
  unfold GTab.relB2
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, hrow⟩
    by_cases hij : i < j
    · refine ⟨i, j, hij, hj, ?_⟩
      simp only [hij, ite_true] at hrow
      by_cases hb : s.β.getD i [] = s.β.getD j []
      · simp only [hb, beq_self_eq_true, ite_true, List.mem_singleton] at hrow
        exact Or.inl ⟨hb, hrow⟩
      · have hb' : (s.β.getD i [] == s.β.getD j []) = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ite_false] at hrow
        refine Or.inr ⟨hb, ?_⟩
        by_cases hany : (s.β.any (charSpan D s.H [csub D (s.β.getD i []) (s.β.getD j [])]).contains) = true
        · simp only [hany, ite_true, List.mem_singleton] at hrow
          exact Or.inl ⟨hany, hrow⟩
        · have hany' : (s.β.any (charSpan D s.H [csub D (s.β.getD i []) (s.β.getD j [])]).contains) = false := by
            simpa using hany
          simp only [hany', Bool.false_eq_true, ite_false, List.mem_singleton] at hrow
          exact Or.inr ⟨hany', hrow⟩
    · simp [hij] at hrow
  · rintro ⟨i, j, hij, hj, h | ⟨hb, h | h⟩⟩
    · refine ⟨i, by omega, j, hj, ?_⟩
      rw [if_pos hij, if_pos (beq_iff_eq.mpr h.1)]
      simp [h.2, b2eqrow]
    · refine ⟨i, by omega, j, hj, ?_⟩
      have hb' : (s.β.getD i [] == s.β.getD j []) = false := by simpa using hb
      rw [if_pos hij, hb', if_neg (by simp), if_pos h.1]
      simp [h.2, b2base, b2s1, b2s2]
    · refine ⟨i, by omega, j, hj, ?_⟩
      have hb' : (s.β.getD i [] == s.β.getD j []) = false := by simpa using hb
      rw [if_pos hij, hb', if_neg (by simp), if_neg (by rw [h.1]; simp)]
      simp [h.2, b2base, b2s1, b2s2, b2s3]


/-! ## 2. The model symbols produced by (B2) and (4.1) are model symbols -/

section Model

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}

theorem eraseAt_sublist {α : Type} : ∀ (l : List α) (i : ℕ), (eraseAt l i).Sublist l
  | [], _ => by simp [eraseAt]
  | x :: t, 0 => by simp [eraseAt]
  | x :: t, i + 1 => by simp only [eraseAt]; exact (eraseAt_sublist t i).cons₂ x

theorem symbol_sorted {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) : s.β.Pairwise LeC := by
  obtain ⟨-, -, -, -, r, -, hβ, -⟩ := (mem_symbols_iff _ _ _).mp hs
  exact ((mem_msets_iff _ _ (nz_sorted _ _ _) _).mp hβ).2.2

/-- `Rel` is preserved when only `β` changes, provided the abstract multiset is the image of the new list. -/
theorem rel_of_fields {s s1 : SNFCert.BC.Sym} {t t₁ : Thm52.Sym G n} (h : Rel E n s t)
    (hH : s1.H = s.H) (hY : s1.Y = s.Y) (hH' : t₁.H = t.H) (hY' : t₁.Y = t.Y)
    (hβ : t₁.β = ((s1.β.map (tc E s.H) : List (G → Circle)) : Multiset (G → Circle))) : Rel E n s1 t₁ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hH, hH']; exact h.1
  · rw [hY, hY']; exact h.2.1
  · rw [hH]; exact hβ

/-- **The symbols `s1`, `s2`, `s'` of the model relations are model symbols.**  Let `s ∈ symbols` correspond to `t`, let `t₁` be an
abstract symbol with the same `H`, `Y` as `t` and `t₁.β = {tc c | c ∈ l}` for a list `l` of model characters of `H`.  Then every
sorted rearrangement `l'` of `l` gives a model symbol `(H, Y, l')`. -/
theorem mem_symbols_of_fields {s : SNFCert.BC.Sym} {t t₁ : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n)
    (h : Rel E n s t) (hH : t₁.H = t.H) {l l' : List Chr} (hp : l'.Perm l) (hsort : l'.Pairwise LeC)
    (hlc : ∀ c ∈ l, c ∈ E.tab.chars E.tab.exponent s.H)
    (hβ : t₁.β = ((l.map (tc E s.H) : List (G → Circle)) : Multiset (G → Circle))) :
    ({ s with β := l' } : SNFCert.BC.Sym) ∈ E.tab.symbols n := by
  obtain ⟨hH0, hne, hab, hY0, r, hr, hβ0, hg⟩ := (mem_symbols_iff _ _ _).mp hs
  have hcard : Multiset.card t₁.β = l.length := by rw [hβ]; simp
  have h1 := t₁.card_pos
  have h2 := t₁.card_le
  have hmemβ : ∀ c ∈ l, tc E s.H c ∈ t₁.β := fun c hc => by
    rw [hβ]; exact Multiset.mem_coe.mpr (List.mem_map_of_mem hc)
  refine (mem_symbols_iff _ _ _).mpr ⟨hH0, hne, hab, hY0, l.length - 1, by omega, ?_, ?_⟩
  · refine (mem_msets_iff _ _ (nz_sorted _ _ _) _).mpr ⟨by simp only []; rw [hp.length_eq]; omega, fun c hc => ?_, hsort⟩
    have hcl : c ∈ l := hp.subset hc
    rw [List.mem_filter]
    refine ⟨hlc c hcl, ?_⟩
    simp only [bne_iff_ne, ne_eq]
    intro hc0
    apply t₁.ne_one _ (hmemβ c hcl)
    rw [hc0]; exact tc_czero E _
  · refine (generates_iff h.1 hab (fun c hc => isHom_of_mem_chars _ _ _ (hlc c (hp.subset hc)))).mpr ?_
    intro x hx hker
    refine t₁.gen x (hH ▸ hx) (fun b hb => ?_)
    rw [hβ] at hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hb)
    exact hker c (hp.symm.subset hc)

/-- Rewriting `getD` as `getElem` for a position inside the list. -/
theorem getD_nil_eq {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) : l.getD i d = l[i] :=
  List.getD_eq_getElem _ _ hi

theorem map_tc_sort (E : GroupEnum G) (H : List ℕ) (l : List Chr) :
    ((((sortBy lexLt l).map (tc E H)) : List (G → Circle)) : Multiset (G → Circle)) =
      (((l.map (tc E H)) : List (G → Circle)) : Multiset (G → Circle)) :=
  Multiset.coe_eq_coe.mpr ((sortBy_perm lexLt l).map _)

/-- Symbols of `FreeSym` are determined by their fields. -/
theorem sym_ext' {t t' : Thm52.Sym G n} (hH : t.H = t'.H) (hY : t.Y = t'.Y) (hβ : t.β = t'.β) : t = t' :=
  Thm52.Sym.ext hH hY hβ

end Model


/-! ## 3. Relation (B2), base part -/

section B2

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}

/-- **Core of (B2).**  Model symbol `s ↔ t`, positions `i < j` with different entries.  Then there is a list `R` with
`β ~ bi :: bj :: R`; the symbols `s1`, `s2` of the model are model symbols; they correspond to abstract symbols `t₁`, `t₂` with
`B2Ctx t t₁ t₂ (tc bi) (tc bj) {tc r | r ∈ R} H̄`; and the model base row is `colEquiv (t − t₁ − t₂)`. -/
theorem B2_core {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n) (h : Rel E n s t)
    {i j : ℕ} (hij : i < j) (hj : j < s.β.length) (hne : s.β.getD i [] ≠ s.β.getD j []) :
    ∃ (R : List Chr) (t₁ t₂ : Thm52.Sym G n) (Hb : Subgroup G),
      s.β.Perm (s.β[i]'(by omega) :: s.β[j] :: R) ∧
      b2s1 E.tab.exponent s i j ∈ E.tab.symbols n ∧ b2s2 E.tab.exponent s i j ∈ E.tab.symbols n ∧
      Rel E n (b2s1 E.tab.exponent s i j) t₁ ∧ Rel E n (b2s2 E.tab.exponent s i j) t₂ ∧
      B2Ctx t t₁ t₂ (tc E s.H (s.β[i]'(by omega))) (tc E s.H s.β[j])
        ((R.map (tc E s.H) : List (G → Circle)) : Multiset (G → Circle)) Hb ∧
      colEquiv E n (Finsupp.single t 1 - Finsupp.single t₁ 1 - Finsupp.single t₂ 1) =
        rowVec (E.tab.symbols n).length (b2base E.tab.exponent (E.tab.symbols n) s i j) := by
  have hD := exponent_pos E.tab
  have hi : i < s.β.length := by omega
  have e_i : s.β.getD i [] = s.β[i] := List.getD_eq_getElem _ _ hi
  have e_j : s.β.getD j [] = s.β[j] := List.getD_eq_getElem _ _ hj
  rw [e_i, e_j] at hne
  obtain ⟨R, hR, -, hset1, hset2⟩ := two_pos s.β i j hij hj
  obtain ⟨hhi, hli⟩ := symbol_isHom hs (List.getElem_mem hi)
  obtain ⟨hhj, hlj⟩ := symbol_isHom hs (List.getElem_mem hj)
  have hl : s.β[i].length = s.β[j].length := hli.trans hlj.symm
  have hδ := isHom_csub hhi hhj
  have hδ' := isHom_csub hhj hhi
  have htδ := toCircle_csub (E := E) (H := s.H) hD hl
  have htδ' := toCircle_csub (E := E) (H := s.H) hD hl.symm
  have hne' : tc E s.H s.β[i] ≠ tc E s.H s.β[j] := fun heq => hne (toCircle_injective h.1 hD hhi hhj heq)
  have hβt : t.β = tc E s.H s.β[i] ::ₘ tc E s.H s.β[j] ::ₘ
      ((R.map (tc E s.H) : List (G → Circle)) : Multiset (G → Circle)) := by
    rw [h.2.2]
    exact (Multiset.coe_eq_coe.mpr (hR.map (tc E s.H)))
  obtain ⟨t₁, t₂, Hb, hctx⟩ := exists_B2Ctx t hβt hne'
  have hs1 : b2s1 E.tab.exponent s i j =
      { s with β := sortBy lexLt (setAt s.β i (csub E.tab.exponent s.β[i] s.β[j])) } := by
    simp only [b2s1, e_i, e_j]
  have hs2 : b2s2 E.tab.exponent s i j =
      { s with β := sortBy lexLt (setAt s.β j (csub E.tab.exponent s.β[j] s.β[i])) } := by
    simp only [b2s2, e_i, e_j]
  have hsub : ∀ c ∈ R, c ∈ s.β := fun c hc => hR.symm.subset (by simp [hc])
  have hbi : s.β[i] ∈ s.β := List.getElem_mem hi
  have hbj : s.β[j] ∈ s.β := List.getElem_mem hj
  -- s1
  have hβ1 : t₁.β = ((setAt s.β i (csub E.tab.exponent s.β[i] s.β[j])).map (tc E s.H) : List (G → Circle)) := by
    rw [hctx.hs₁]
    refine Eq.trans ?_ (Multiset.coe_eq_coe.mpr ((hset1 _).map (tc E s.H))).symm
    simp only [List.map_cons, Multiset.cons_coe, htδ]
  have hlc1 : ∀ c ∈ setAt s.β i (csub E.tab.exponent s.β[i] s.β[j]), c ∈ E.tab.chars E.tab.exponent s.H := by
    intro c hc
    have := (hset1 (csub E.tab.exponent s.β[i] s.β[j])).subset hc
    rcases List.mem_cons.mp this with rfl | this
    · exact mem_chars_of_isHom h.1 hδ
    · rcases List.mem_cons.mp this with rfl | this
      · exact (symbol_chars hs _ hbj).1
      · exact (symbol_chars hs _ (hsub _ this)).1
  have hm1 := mem_symbols_of_fields hs h hctx.hH₁ (sortBy_perm lexLt _) (sortBy_sorted _) hlc1 hβ1
  have hr1 : Rel E n (b2s1 E.tab.exponent s i j) t₁ := by
    rw [hs1]
    exact rel_of_fields h rfl rfl hctx.hH₁ hctx.hY₁ (by rw [map_tc_sort]; exact hβ1)
  -- s2
  have hβ2 : t₂.β = ((setAt s.β j (csub E.tab.exponent s.β[j] s.β[i])).map (tc E s.H) : List (G → Circle)) := by
    rw [hctx.hs₂]
    refine Eq.trans ?_ (Multiset.coe_eq_coe.mpr ((hset2 _).map (tc E s.H))).symm
    simp only [List.map_cons, Multiset.cons_coe, htδ']
  have hlc2 : ∀ c ∈ setAt s.β j (csub E.tab.exponent s.β[j] s.β[i]), c ∈ E.tab.chars E.tab.exponent s.H := by
    intro c hc
    have := (hset2 (csub E.tab.exponent s.β[j] s.β[i])).subset hc
    rcases List.mem_cons.mp this with rfl | this
    · exact (symbol_chars hs _ hbi).1
    · rcases List.mem_cons.mp this with rfl | this
      · exact mem_chars_of_isHom h.1 hδ'
      · exact (symbol_chars hs _ (hsub _ this)).1
  have hm2 := mem_symbols_of_fields hs h hctx.hH₂ (sortBy_perm lexLt _) (sortBy_sorted _) hlc2 hβ2
  have hr2 : Rel E n (b2s2 E.tab.exponent s i j) t₂ := by
    rw [hs2]
    exact rel_of_fields h rfl rfl hctx.hH₂ hctx.hY₂ (by rw [map_tc_sort]; exact hβ2)
  refine ⟨R, t₁, t₂, Hb, hR, ?_, ?_, hr1, hr2, hctx, ?_⟩
  · rw [hs1]; exact hm1
  · rw [hs2]; exact hm2
  · exact colEquiv_row3 hs (by rw [hs1]; exact hm1) (by rw [hs2]; exact hm2) h hr1 hr2

end B2

end SNFCert.Roadmap.RelBridge
