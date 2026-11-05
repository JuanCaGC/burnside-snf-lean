import Mathlib
import SNFCert.Roadmap.RelBridgeBase
import SNFCert.Roadmap.Thm52Rel

/-!
# B6b-2, part 2 — the `Θ₂` term of relation (B2): kernel, restriction, side condition

The model (`SNFCert/BC/Model.lean`, `GTab.relB2`) adds to a (B2) row with `δ = b_i − b_j` (`csub`), when **no**
`b_k ∈ ⟨δ⟩` (`s.β.any (charSpan D H [δ]).contains = false`), the column of the symbol

    s₃ = (H̄, Y, sortBy lexLt (β.map (restrictChr H H̄))),     H̄ = H.filter (fun x => Chr.val H δ x == 0)   (= ker δ).

R7 (`Thm52Rel.lean`) has `theta true s δ' Hb = if ∃ c ∈ s.β, ∃ m : ℤ, c = δ' ^ m then 0 else rF s Hb`, with
`Hb = ker δ'` (hypothesis `hHb : x ∈ Hb ↔ x ∈ s.H ∧ b₁ x = b₂ x` of `B2Ctx`) and `rF s Hb = (Hb, Y, β|_Hb)` or `0`.

**Results (PROVED, arbitrary `E : GroupEnum G`, arbitrary `n`), for a model symbol `s ↔ t` and a model character `δ`
(`isHom`, e.g. `δ = csub bi bj`; its Circle image is `d = tc δ`):**

* `isListOf_kernel`      : the model's `H̄` *is* the subgroup `kerChr = {x ∈ t.H | d x = 1}` (`IsListOf`);
* `tc_restrictChr`       : `toCircle K (restrictChr H K b) = res Ks (toCircle H b)` (R7's `Set.mulIndicator` restriction);
* `isHom_restrictChr`    : the restricted value list is again a model character;
* `side_iff_not_zf`      : "some `b_k ∈ ⟨δ⟩`" (model) ⇔ `¬ ZF t kerChr` (`β|_H̄` has a zero entry; via `mem_charSpan_iff`);
* `side_iff_theta`       : "some `b_k ∈ ⟨δ⟩`" ⇔ "`∃ c ∈ t.β, ∃ m : ℤ, c = d ^ m`" (the condition inside R7's `theta`);
* `restrictSym_bridge`   : when there is no such `b_k`, `s₃` is a model symbol and corresponds to `t.restr H̄` (R7's `rF`);
* `theta_row_eq`         : **the `Θ₂` contribution of the model's row equals R7's `theta true t d kerChr`** under `symbolsEquiv`.

`d = b₁ * b₂⁻¹` for `δ = csub bi bj` is the content of B6b-1 (`toCircle` of `csub`); here `δ` is arbitrary on purpose, so that
this file does not depend on column indices or on positions in `β`.
-/

namespace SNFCert.Roadmap.RelBridge

open SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SubgroupBridge SNFCert.Roadmap.SymBridge
open SNFCert.Roadmap.Thm52

section Kernel

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {H : List ℕ} {Hs : Subgroup G} {n : ℕ}

/-- `{x ∈ Hs | d x = 1}` for a character `d` of `Hs`. -/
def kerSub (Hs : Subgroup G) (d : G → Circle) (hd : IsChr Hs d) : Subgroup G where
  carrier := {x | x ∈ Hs ∧ d x = 1}
  mul_mem' := fun {x y} hx hy => ⟨Hs.mul_mem hx.1 hy.1, by rw [hd.2 x hx.1 y hy.1, hx.2, hy.2, one_mul]⟩
  one_mem' := ⟨Hs.one_mem, isChr_one hd⟩
  inv_mem' := fun {x} hx => ⟨Hs.inv_mem hx.1, by
    have := hd.2 x⁻¹ (Hs.inv_mem hx.1) x hx.1
    rw [inv_mul_cancel, isChr_one hd, hx.2, mul_one] at this
    exact this.symm⟩

theorem mem_kerSub {d : G → Circle} {hd : IsChr Hs d} {x : G} : x ∈ kerSub Hs d hd ↔ x ∈ Hs ∧ d x = 1 := Iff.rfl

/-- **REVIEW (`ker δ`).**  The subgroup `ker δ = {x ∈ t.H | d x = 1}` (`d = toCircle δ`), as used by the abstract (4.2):
for `δ = b₁ − b₂` it is `{x ∈ H | b₁ x = b₂ x}` (`B2Ctx.hHb`). -/
noncomputable def kerChr (hL : IsListOf E H Hs) {δ : Chr} (hδ : E.tab.isHom E.tab.exponent H δ = true) : Subgroup G :=
  kerSub Hs (tc E H δ) (toCircle_isChr hL (exponent_pos _) hδ)

theorem mem_kerChr (hL : IsListOf E H Hs) {δ : Chr} (hδ : E.tab.isHom E.tab.exponent H δ = true) {x : G} :
    x ∈ kerChr hL hδ ↔ x ∈ Hs ∧ tc E H δ x = 1 := Iff.rfl

theorem kerChr_le (hL : IsListOf E H Hs) {δ : Chr} (hδ : E.tab.isHom E.tab.exponent H δ = true) :
    kerChr hL hδ ≤ Hs := fun _ hx => hx.1

/-- If `d = tc δ` is `b₁ * b₂⁻¹` then `ker δ = {x ∈ H | b₁ x = b₂ x}` (the hypothesis `hHb` of R7's `B2Ctx`). -/
theorem mem_kerChr_of_eq (hL : IsListOf E H Hs) {δ : Chr} (hδ : E.tab.isHom E.tab.exponent H δ = true)
    {b₁ b₂ : G → Circle} (hd : tc E H δ = b₁ * b₂⁻¹) {x : G} :
    x ∈ kerChr hL hδ ↔ x ∈ Hs ∧ b₁ x = b₂ x := by
  rw [mem_kerChr, hd]
  simp only [Pi.mul_apply, Pi.inv_apply, mul_inv_eq_one]

/-- `toCircle χ x = 1` iff the value is `0` (on `H`, for entries `< D`). -/
theorem tc_eq_one_iff (_hL : IsListOf E H Hs) {D : ℕ} (hD : 0 < D) {χ : Chr} (hχ : ∀ x ∈ χ, x < D)
    {x : G} (hx : idx E x ∈ H) : toCircle E D H χ x = 1 ↔ Chr.val H χ (idx E x) = 0 := by
  simp only [toCircle, hx, ↓reduceIte]
  have h1 : (1 : Circle) = zeta D ^ 0 := (pow_zero _).symm
  rw [h1, zeta_pow_eq_iff hD, Nat.zero_mod, Nat.mod_eq_of_lt (CharBridge.val_lt hD hχ H _)]

/-- **The kernel list.**  The model's `H̄ = H.filter (val δ == 0)` is the index list of `ker δ`. -/
theorem isListOf_kernel (hL : IsListOf E H Hs) {δ : Chr} (hδ : E.tab.isHom E.tab.exponent H δ = true) :
    IsListOf E (H.filter fun x => Chr.val H δ x == 0) (kerChr hL hδ) := by
  have hD := exponent_pos E.tab
  obtain ⟨-, hlt, -⟩ := (isHom_iff _ _ _ _).mp hδ
  refine ⟨hL.nodup.filter _, fun x hx => hL.lt x (List.mem_filter.mp hx).1, fun g => ?_⟩
  rw [mem_kerChr, List.mem_filter, hL.mem_iff]
  constructor
  · rintro ⟨hg, h1⟩
    exact ⟨hg, by simpa using (tc_eq_one_iff hL hD hlt hg).mp h1⟩
  · rintro ⟨hg, h1⟩
    exact ⟨hg, (tc_eq_one_iff hL hD hlt hg).mpr (by simpa using h1)⟩

/-- the filtered list is `kernelOf` of `Declarative.lean` (`decide (… = 0)` versus `… == 0`). -/
theorem filter_eq_kernelOf (H : List ℕ) (δ : Chr) :
    (H.filter fun x => Chr.val H δ x == 0) = kernelOf H δ := by
  simp [kernelOf, beq_eq_decide]

end Kernel

section Restrict

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {H K : List ℕ} {Hs Ks : Subgroup G} {n : ℕ}

/-- **REVIEW (restriction).**  For `K ⊆ H` (both subgroup lists), `toCircle K (restrictChr H K b) = res Ks (toCircle H b)`:
the model restricts a value list to the entries at the elements of `K`; R7 restricts the function `G → Circle`
by `Set.mulIndicator Ks` (values on `Ks`, `1` elsewhere). -/
theorem tc_restrictChr (_hL : IsListOf E H Hs) (hK : IsListOf E K Ks) (hKH : ∀ x ∈ K, x ∈ H) (b : Chr) :
    tc E K (GTab.restrictChr H K b) = res Ks (tc E H b) := by
  funext x
  by_cases hx : idx E x ∈ K
  · have hxK : x ∈ Ks := (hK.mem_iff x).mpr hx
    rw [res_of_mem hxK]
    simp only [tc, toCircle, hx, hKH _ hx, ↓reduceIte]
    unfold GTab.restrictChr
    rw [CharBridge.val_map _ _ hx]
  · have hxK : x ∉ Ks := fun h => hx ((hK.mem_iff x).mp h)
    rw [res_of_not_mem hxK]
    simp [tc, toCircle, hx]

theorem restrictChr_le (hL : IsListOf E H Hs) (hK : IsListOf E K Ks) (hKH : ∀ x ∈ K, x ∈ H) : Ks ≤ Hs :=
  fun g hg => (hL.mem_iff g).mpr (hKH _ ((hK.mem_iff g).mp hg))

/-- The restriction of a model character of `H` to a sub-list `K` is a model character of `K`. -/
theorem isHom_restrictChr (hL : IsListOf E H Hs) (hK : IsListOf E K Ks) (hKH : ∀ x ∈ K, x ∈ H) {b : Chr}
    (hb : E.tab.isHom E.tab.exponent H b = true) :
    E.tab.isHom E.tab.exponent K (GTab.restrictChr H K b) = true := by
  have hD := exponent_pos E.tab
  obtain ⟨-, hlt, -⟩ := (isHom_iff _ _ _ _).mp hb
  refine isHom_of_tc hK hD (by simp [GTab.restrictChr]) (fun x hx => ?_) ?_
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact CharBridge.val_lt hD hlt H _
  · have := tc_restrictChr hL hK hKH b
    unfold tc at this
    rw [this]
    exact (toCircle_isChr hL hD hb).res (restrictChr_le hL hK hKH)

/-- A restricted character is trivial iff its `toCircle` restriction is trivial. -/
theorem restrictChr_eq_czero_iff (hL : IsListOf E H Hs) (hK : IsListOf E K Ks) (hKH : ∀ x ∈ K, x ∈ H) {b : Chr}
    (hb : E.tab.isHom E.tab.exponent H b = true) :
    GTab.restrictChr H K b = czero K ↔ res Ks (tc E H b) = 1 := by
  have hD := exponent_pos E.tab
  rw [← tc_restrictChr hL hK hKH b]
  constructor
  · intro h; rw [h]; exact tc_czero E K
  · intro h
    exact toCircle_injective hK hD (isHom_restrictChr hL hK hKH hb) (isHom_czero _ hD _)
      (h.trans (tc_czero E K).symm)

end Restrict

section Multiples

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {H : List ℕ}

theorem val_cnsmul (D k : ℕ) (a : Chr) (H : List ℕ) (y : ℕ) :
    Chr.val H (cnsmul D k a) y = (k * Chr.val H a y) % D := by
  unfold Chr.val
  by_cases hp : posOf y H < a.length
  · rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ (by simpa [length_cnsmul] using hp)]
    simp [cnsmul]
  · rw [getD_zero_of_ge a (by omega), getD_zero_of_ge _ (by rw [length_cnsmul]; omega)]
    simp

/-- `toCircle` of the `k`-fold multiple of a model character is the `k`-th power. -/
theorem tc_cnsmul {D : ℕ} (hD : 0 < D) (k : ℕ) (a : Chr) (E : GroupEnum G) (H : List ℕ) :
    toCircle E D H (cnsmul D k a) = toCircle E D H a ^ k := by
  funext x
  by_cases h : idx E x ∈ H
  · simp only [toCircle, h, ↓reduceIte, Pi.pow_apply, val_cnsmul, zeta_pow_mod hD, pow_mul']
  · simp [toCircle, h]

end Multiples

section Side

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}

/-- Data extracted from `s ∈ symbols`, `s ↔ t`: `s.H ∈ subgroups` and the table facts used by `mem_charSpan_iff`. -/
theorem sym_H_facts {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) :
    s.H.Nodup ∧ (∀ x ∈ s.H, ∀ y ∈ s.H, E.tab.mul x y ∈ s.H) := by
  obtain ⟨hHm, -⟩ := symbol_spec E.tab n hs
  obtain ⟨hnd, -, hcl⟩ := subgroups_spec E.tab E.isGroupTab _ hHm
  exact ⟨hnd, hcl⟩

/-- **Side condition, model ⇔ restriction.**  For `δ` a model character of `H`: some `b_k ∈ ⟨δ⟩` (the test of `relB2`)
iff some `b_k` becomes the zero character on `ker δ`. (This is `side_condition_iff` for a general `δ`.) -/
theorem side_iff_restrict {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) {δ : Chr}
    (hδ : E.tab.isHom E.tab.exponent s.H δ = true) :
    (∃ b ∈ s.β, b ∈ charSpan E.tab.exponent s.H [δ]) ↔
      ∃ b ∈ s.β, GTab.restrictChr s.H (s.H.filter fun x => Chr.val s.H δ x == 0) b =
        czero (s.H.filter fun x => Chr.val s.H δ x == 0) := by
  have : NeZero E.tab.exponent := ⟨(exponent_pos E.tab).ne'⟩
  obtain ⟨hnd, hcl⟩ := sym_H_facts hs
  obtain ⟨-, hβ⟩ := symbol_spec E.tab n hs
  have hZ : ∀ b ∈ s.β, ZHom E.tab E.tab.exponent s.H b := fun b hb => ZHom.of_isHom _ _ _ (hβ b hb)
  have hZδ := ZHom.of_isHom _ _ _ hδ
  rw [filter_eq_kernelOf]
  constructor
  · rintro ⟨b, hb, hmem⟩
    exact ⟨b, hb, (restrict_eq_czero_iff _ _ _).mpr ((mem_charSpan_iff E.tab _ _ hnd hcl (hZ b hb) hZδ).mp hmem)⟩
  · rintro ⟨b, hb, hmem⟩
    exact ⟨b, hb, (mem_charSpan_iff E.tab _ _ hnd hcl (hZ b hb) hZδ).mpr ((restrict_eq_czero_iff _ _ _).mp hmem)⟩

variable {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} {δ : Chr}

/-- **Side condition, model ⇔ `¬ ZF`.**  Some `b_k ∈ ⟨δ⟩` iff `β|_{ker δ}` has a trivial member, i.e. R7's `ZF t (ker δ)` fails. -/
theorem side_iff_not_zf (hs : s ∈ E.tab.symbols n) (h : SymBridge.Rel E n s t)
    (hδ : E.tab.isHom E.tab.exponent s.H δ = true) :
    (∃ b ∈ s.β, b ∈ charSpan E.tab.exponent s.H [δ]) ↔ ¬ ZF t (kerChr h.1 hδ) := by
  have hK := isListOf_kernel h.1 hδ
  have hKH : ∀ x ∈ s.H.filter (fun x => Chr.val s.H δ x == 0), x ∈ s.H := fun x hx => (List.mem_filter.mp hx).1
  have hβ := symbol_chars hs
  rw [side_iff_restrict hs hδ]
  simp only [ZF, not_forall, ne_eq, not_not, exists_prop]
  constructor
  · rintro ⟨b, hb, hz⟩
    refine ⟨tc E s.H b, ?_, ?_⟩
    · rw [h.2.2]; exact Multiset.mem_coe.mpr (List.mem_map_of_mem hb)
    · exact (restrictChr_eq_czero_iff h.1 hK hKH (isHom_of_mem_chars _ _ _ (hβ b hb))).mp hz
  · rintro ⟨c, hc, hz⟩
    rw [h.2.2] at hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hc)
    exact ⟨b, hb, (restrictChr_eq_czero_iff h.1 hK hKH (isHom_of_mem_chars _ _ _ (hβ b hb))).mpr hz⟩

/-- **Side condition, model ⇔ the condition inside R7's `theta`.**  Some `b_k ∈ ⟨δ⟩` iff some `c ∈ t.β` is an integer power
of `d = toCircle δ`. -/
theorem side_iff_theta (hs : s ∈ E.tab.symbols n) (h : SymBridge.Rel E n s t)
    (hδ : E.tab.isHom E.tab.exponent s.H δ = true) :
    (∃ b ∈ s.β, b ∈ charSpan E.tab.exponent s.H [δ]) ↔
      ∃ c ∈ t.β, ∃ m : ℤ, c = (tc E s.H δ) ^ m := by
  have hD := exponent_pos E.tab
  have : NeZero E.tab.exponent := ⟨hD.ne'⟩
  obtain ⟨hδL, hδlt, -⟩ := (isHom_iff _ _ _ _).mp hδ
  constructor
  · rintro ⟨b, hb, hmem⟩
    obtain ⟨j, rfl⟩ := charSpan_sound E.tab.exponent s.H δ hδlt hδL hmem
    refine ⟨tc E s.H (cnsmul E.tab.exponent j δ), ?_, (j : ℤ), ?_⟩
    · rw [h.2.2]; exact Multiset.mem_coe.mpr (List.mem_map_of_mem hb)
    · rw [zpow_natCast]; exact tc_cnsmul hD j δ E s.H
  · rintro ⟨c, hc, m, hcm⟩
    rw [side_iff_not_zf hs h hδ]
    intro hzf
    refine hzf c hc ?_
    funext x
    by_cases hx : x ∈ kerChr h.1 hδ
    · rw [res_of_mem hx, hcm]
      show (tc E s.H δ x) ^ m = 1
      rw [((mem_kerChr h.1 hδ).mp hx).2, one_zpow]
    · rw [res_of_not_mem hx]; rfl

end Side

section Bridge

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}
variable {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} {δ : Chr}

/-- **REVIEW (`s₃`, the `Θ₂` symbol of `relB2`).**  `(H̄, Y, β|_H̄)` with `H̄ = H.filter (val δ == 0)`, `β|_H̄` the restricted
characters, re-sorted; literally the `s3` built in `GTab.relB2` (`Model.lean`). -/
def restrictSym (s : SNFCert.BC.Sym) (δ : Chr) : SNFCert.BC.Sym :=
  { H := s.H.filter fun x => Chr.val s.H δ x == 0, Y := s.Y,
    β := sortBy lexLt (s.β.map (GTab.restrictChr s.H (s.H.filter fun x => Chr.val s.H δ x == 0))) }

/-- `restrictSym` is `Sym.restrict` of `Declarative.lean` at `kernelOf`. -/
theorem restrictSym_eq_restrict (s : SNFCert.BC.Sym) (δ : Chr) :
    restrictSym s δ = SNFCert.BC.Sym.restrict s (kernelOf s.H δ) := by
  simp [restrictSym, SNFCert.BC.Sym.restrict, filter_eq_kernelOf]

/-- The test of `relB2` (`s.β.any span.contains`) as a statement about members. -/
theorem any_iff (s : SNFCert.BC.Sym) (sp : List Chr) :
    (s.β.any sp.contains) = true ↔ ∃ b ∈ s.β, b ∈ sp := by
  simp [List.any_eq_true]

theorem zf_of_no (hs : s ∈ E.tab.symbols n) (h : SymBridge.Rel E n s t)
    (hδ : E.tab.isHom E.tab.exponent s.H δ = true)
    (hno : ¬ ∃ b ∈ s.β, b ∈ charSpan E.tab.exponent s.H [δ]) : ZF t (kerChr h.1 hδ) :=
  not_not.mp (fun hnz => hno ((side_iff_not_zf hs h hδ).mpr hnz))

/-- **`Θ₂` symbol, one generator, symbol level.**  If no `b_k ∈ ⟨δ⟩`, then `s₃ = (H̄, Y, β|_H̄)` is a model symbol and it
corresponds to R7's restricted symbol `t.restr (ker δ)` (`Sym.restr`), the one in `rF t (ker δ)`. -/
theorem restrictSym_bridge (hs : s ∈ E.tab.symbols n) (h : SymBridge.Rel E n s t)
    (hδ : E.tab.isHom E.tab.exponent s.H δ = true)
    (hno : ¬ ∃ b ∈ s.β, b ∈ charSpan E.tab.exponent s.H [δ]) :
    restrictSym s δ ∈ E.tab.symbols n ∧
      SymBridge.Rel E n (restrictSym s δ)
        (t.restr (kerChr h.1 hδ) (kerChr_le h.1 hδ) (zf_of_no hs h hδ hno)) := by
  have hK := isListOf_kernel h.1 hδ
  have hKH : ∀ x ∈ s.H.filter (fun x => Chr.val s.H δ x == 0), x ∈ s.H := fun x hx => (List.mem_filter.mp hx).1
  have hβ := symbol_chars hs
  obtain ⟨hHm, -⟩ := symbol_spec E.tab n hs
  obtain ⟨-, -, -, hYm, -⟩ := (mem_symbols_iff _ _ _).mp hs
  exact transport (E := E) (n := n)
    (t' := t.restr (kerChr h.1 hδ) (kerChr_le h.1 hδ) (zf_of_no hs h hδ hno))
    (l := s.β.map (GTab.restrictChr s.H (s.H.filter fun x => Chr.val s.H δ x == 0)))
    hK h.2.1 ((subgroups_sorted _ _ hHm).filter _) (subgroups_sorted _ _ ((mem_ysOf _ _ _).mp hYm).1)
    (fun χ hχ => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hχ
      exact mem_chars_of_isHom hK (isHom_restrictChr h.1 hK hKH (isHom_of_mem_chars _ _ _ (hβ b hb))))
    (by
      show _ = t.β.map (res (kerChr h.1 hδ))
      refine Eq.trans ?_ (congrArg (Multiset.map (res (kerChr h.1 hδ))) h.2.2.symm)
      rw [Multiset.map_coe, List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun b hb => ?_)
      exact tc_restrictChr h.1 hK hKH b)

/-- **The `Θ₂` contribution of a (B2) row = R7's `theta true`.**  The model adds nothing when some `b_k ∈ ⟨δ⟩`
(`s.β.any span.contains`) and the column of `s₃ = restrictSym s δ` otherwise (with sign `−`); R7's
`theta true t d (ker δ)` is `0` when `∃ c ∈ t.β, ∃ m : ℤ, c = d ^ m` and `rF t (ker δ)` otherwise.  Under `symbolsEquiv` they agree
(here `d = tc δ`; for `δ = csub bi bj` this is `b₁ * b₂⁻¹`). -/
theorem theta_row_eq (hs : s ∈ E.tab.symbols n) (h : SymBridge.Rel E n s t)
    (hδ : E.tab.isHom E.tab.exponent s.H δ = true) :
    Thm52.theta true t (tc E s.H δ) (kerChr h.1 hδ) =
      if hany : (s.β.any (charSpan E.tab.exponent s.H [δ]).contains) = true then 0
      else Finsupp.single (symbolsEquiv E n
        ⟨restrictSym s δ, (restrictSym_bridge hs h hδ (fun hx => hany ((any_iff _ _).mpr hx))).1⟩) 1 := by
  classical
  have hiff := side_iff_theta hs h hδ
  have hth : Thm52.theta true t (tc E s.H δ) (kerChr h.1 hδ) =
      if (∃ c ∈ t.β, ∃ m : ℤ, c = (tc E s.H δ) ^ m) then 0 else rF t (kerChr h.1 hδ) := by
    simp [Thm52.theta]
  rw [hth]
  by_cases hany : (s.β.any (charSpan E.tab.exponent s.H [δ]).contains) = true
  · have h1 := hiff.mp ((any_iff _ _).mp hany)
    simp only [hany, h1, dite_true, ite_true]
  · have hno : ¬ ∃ b ∈ s.β, b ∈ charSpan E.tab.exponent s.H [δ] := fun hx => hany ((any_iff _ _).mpr hx)
    have h1 : ¬ ∃ c ∈ t.β, ∃ m : ℤ, c = (tc E s.H δ) ^ m := fun hc => hno (hiff.mpr hc)
    simp only [hany, h1, ite_false]
    rw [rF_eq_single (kerChr_le h.1 hδ) (zf_of_no hs h hδ hno)]
    have := rel_fun (E := E) (symOfModel_rel (restrictSym_bridge hs h hδ hno).1) (restrictSym_bridge hs h hδ hno).2
    exact congrArg (fun u => Finsupp.single u (1 : ℤ)) this.symm

end Bridge

end SNFCert.Roadmap.RelBridge

#print axioms SNFCert.Roadmap.RelBridge.isListOf_kernel
#print axioms SNFCert.Roadmap.RelBridge.tc_restrictChr
#print axioms SNFCert.Roadmap.RelBridge.isHom_restrictChr
#print axioms SNFCert.Roadmap.RelBridge.side_iff_not_zf
#print axioms SNFCert.Roadmap.RelBridge.side_iff_theta
#print axioms SNFCert.Roadmap.RelBridge.restrictSym_bridge
#print axioms SNFCert.Roadmap.RelBridge.theta_row_eq
