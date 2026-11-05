import Mathlib
import SNFCert.Roadmap.RelBridgeV

/-!
# B6b-1, part 3 — characters: `cneg`, `csub`; the abstract symbols of (4.1)/(4.2)

(Model-level relation (B2) is in `RelBridgeB2b.lean`.)

* **Character algebra** (`val_cneg`, `toCircle_cneg`, `toCircle_csub`, `isHom_csub`): the model's `cneg`, `csub` are, via
  `toCircle`, inversion and `a * b⁻¹` of Circle-valued characters.
* **Abstract side** (`IsChr.mul`, `IsChr.inv`, `eqSub`, `exists_B2Ctx`, `exists_eqSym`): from a symbol `t` with
  `t.β = b₁ ::ₘ b₂ ::ₘ rest` (`b₁ ≠ b₂`) there are symbols `t₁ = (b₁b₂⁻¹, b₂, rest)`, `t₂ = (b₁, b₂b₁⁻¹, rest)` and a subgroup
  `H̄ = {x ∈ H | b₁ x = b₂ x}` with `B2Ctx t t₁ t₂ b₁ b₂ rest H̄`; from `t.β = b ::ₘ b ::ₘ rest` the symbol `t' = (b, rest)`.
  These are the *abstract* instances of (4.1) and (4.2) that the model rows are matched against.

All PROVED.
-/

namespace SNFCert.Roadmap.RelBridge

open SNFCert SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SymBridge SNFCert.Roadmap.Thm52

/-! ## 1. `cneg`, `csub` in the model -/

section Chars

variable {G : Type} [Group G] [DecidableEq G]

theorem val_cneg {D : ℕ} (hD : 0 < D) (H : List ℕ) (b : Chr) (x : ℕ) :
    Chr.val H (cneg D b) x = (D - Chr.val H b x % D) % D := by
  unfold Chr.val
  by_cases hp : posOf x H < b.length
  · have hp' : posOf x H < (cneg D b).length := by rw [length_cneg]; exact hp
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp']
    simp [cneg]
  · rw [getD_zero_of_ge b (by omega), getD_zero_of_ge _ (by rw [length_cneg]; omega)]
    simp

theorem zeta_neg_pow {D : ℕ} (hD : 0 < D) (v : ℕ) : zeta D ^ ((D - v % D) % D) = (zeta D ^ v)⁻¹ := by
  rw [zeta_pow_mod hD]
  apply eq_inv_of_mul_eq_one_left
  have hz : zeta D ^ D = 1 := by
    have := pow_orderOf_eq_one (zeta D)
    rwa [orderOf_zeta hD] at this
  rw [← zeta_pow_mod hD v, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt _ hD).le]
  exact hz

/-- **REVIEW:** `toCircle` turns `cneg` into inversion. -/
theorem toCircle_cneg {D : ℕ} (hD : 0 < D) (E : GroupEnum G) (H : List ℕ) (b : Chr) :
    toCircle E D H (cneg D b) = (toCircle E D H b)⁻¹ := by
  funext g
  by_cases h : idx E g ∈ H
  · simp only [toCircle, h, ite_true, Pi.inv_apply, val_cneg hD, zeta_neg_pow hD]
  · simp [toCircle, h]

/-- **REVIEW:** `toCircle` turns `csub a b` into `a * b⁻¹` (for characters of the same length). -/
theorem toCircle_csub {D : ℕ} (hD : 0 < D) {a b : Chr} (hl : a.length = b.length) (E : GroupEnum G) (H : List ℕ) :
    toCircle E D H (csub D a b) = toCircle E D H a * (toCircle E D H b)⁻¹ := by
  unfold csub
  rw [toCircle_cadd hD (by rw [length_cneg]; exact hl), toCircle_cneg hD]

/-- A `ZHom` (additive in `ZMod D`, entries `< D`) is an `isHom`. -/
theorem isHom_of_zhom {T : GTab} {D : ℕ} [NeZero D] {H : List ℕ} {χ : Chr} (h : ZHom T D H χ) :
    T.isHom D H χ = true := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  obtain ⟨hl, hlt, hhom⟩ := h
  rw [isHom_iff]
  refine ⟨hl, hlt, fun a ha c hc => ?_⟩
  have h1 := hhom a ha c hc
  rw [zc_pos, zc_pos, zc_pos] at h1
  have h2 : ((Chr.val H χ (T.mul a c) : ℕ) : ZMod D) = ((Chr.val H χ a + Chr.val H χ c : ℕ) : ZMod D) := by
    rw [h1]; push_cast; rfl
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
  rwa [Nat.mod_eq_of_lt (SNFCert.BC.val_lt hD hlt _)] at h3

theorem isHom_csub {E : GroupEnum G} {H : List ℕ} {a b : Chr} (ha : E.tab.isHom E.tab.exponent H a = true)
    (hb : E.tab.isHom E.tab.exponent H b = true) : E.tab.isHom E.tab.exponent H (csub E.tab.exponent a b) = true := by
  have : NeZero E.tab.exponent := ⟨(exponent_pos E.tab).ne'⟩
  exact isHom_of_zhom (zhom_csub _ _ _ (ZHom.of_isHom _ _ _ ha) (ZHom.of_isHom _ _ _ hb))

end Chars

/-! ## 2. Abstract side -/

section Abstract

variable {G : Type*} [Group G] {n : ℕ}

end Abstract

end SNFCert.Roadmap.RelBridge

namespace SNFCert.Roadmap.Thm52

variable {G : Type*} [Group G]

theorem IsChr.mul' {H : Subgroup G} {b b' : G → Circle} (hb : IsChr H b) (hb' : IsChr H b') : IsChr H (b * b') :=
  ⟨fun g hg => by simp [hb.1 g hg, hb'.1 g hg], fun x hx y hy => by
    simp only [Pi.mul_apply, hb.2 x hx y hy, hb'.2 x hx y hy]; exact mul_mul_mul_comm _ _ _ _⟩

theorem IsChr.inv' {H : Subgroup G} {b : G → Circle} (hb : IsChr H b) : IsChr H b⁻¹ :=
  ⟨fun g hg => by simp [hb.1 g hg], fun x hx y hy => by
    simp only [Pi.inv_apply, hb.2 x hx y hy, mul_inv]⟩

theorem IsChr.one' (H : Subgroup G) : IsChr H (1 : G → Circle) := ⟨fun _ _ => rfl, fun _ _ _ _ => by simp⟩

theorem IsChr.apply_one {H : Subgroup G} {b : G → Circle} (hb : IsChr H b) : b 1 = 1 := by
  have h := hb.2 1 H.one_mem 1 H.one_mem
  rw [mul_one] at h
  exact mul_left_cancel (a := b 1) (by rw [mul_one]; exact h.symm)

theorem IsChr.apply_inv {H : Subgroup G} {b : G → Circle} (hb : IsChr H b) {x : G} (hx : x ∈ H) :
    b x⁻¹ = (b x)⁻¹ := by
  have h := hb.2 x hx x⁻¹ (H.inv_mem hx)
  rw [mul_inv_cancel, hb.apply_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end SNFCert.Roadmap.Thm52

namespace SNFCert.Roadmap.RelBridge

open SNFCert SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SymBridge SNFCert.Roadmap.Thm52

section Abstract

variable {G : Type*} [Group G] {n : ℕ}

/-- **REVIEW:** `H̄ = {x ∈ H | b₁ x = b₂ x} = ker(b₁ b₂⁻¹)` as a subgroup of `G` (the subgroup `Hb` of `B2Ctx`). -/
def eqSub (H : Subgroup G) (b₁ b₂ : G → Circle) (h₁ : IsChr H b₁) (h₂ : IsChr H b₂) : Subgroup G where
  carrier := {x | x ∈ H ∧ b₁ x = b₂ x}
  mul_mem' := fun {x y} hx hy => ⟨H.mul_mem hx.1 hy.1, by
    rw [h₁.2 x hx.1 y hy.1, h₂.2 x hx.1 y hy.1, hx.2, hy.2]⟩
  one_mem' := ⟨H.one_mem, by rw [h₁.apply_one, h₂.apply_one]⟩
  inv_mem' := fun {x} hx => ⟨H.inv_mem hx.1, by rw [h₁.apply_inv hx.1, h₂.apply_inv hx.1, hx.2]⟩

theorem mem_eqSub {H : Subgroup G} {b₁ b₂ : G → Circle} {h₁ : IsChr H b₁} {h₂ : IsChr H b₂} (x : G) :
    x ∈ eqSub H b₁ b₂ h₁ h₂ ↔ x ∈ H ∧ b₁ x = b₂ x := Iff.rfl

/-- The symbol `(H, Y, β')` with the same `H`, `Y` as `t` and a new multiset `β'` (all axioms supplied). -/
def symWithβ (t : Thm52.Sym G n) (β : Multiset (G → Circle)) (h1 : ∀ b ∈ β, IsChr t.H b) (h2 : ∀ b ∈ β, b ≠ 1)
    (h3 : 0 < Multiset.card β) (h4 : Multiset.card β ≤ n)
    (h5 : ∀ x ∈ t.H, (∀ b ∈ β, b x = 1) → x = 1) : Thm52.Sym G n :=
  ⟨t.H, t.Y, t.hHY, t.hY, β, h1, h2, h3, h4, h5⟩

/-- **REVIEW (4.2), abstract side.**  If `t.β = b₁ ::ₘ b₂ ::ₘ rest` with `b₁ ≠ b₂` then `t₁ = (b₁b₂⁻¹, b₂, rest)`,
`t₂ = (b₁, b₂b₁⁻¹, rest)` are symbols and `H̄ = {b₁ = b₂}` is a subgroup, i.e. `B2Ctx t t₁ t₂ b₁ b₂ rest H̄` holds. -/
theorem exists_B2Ctx (t : Thm52.Sym G n) {b₁ b₂ : G → Circle} {rest : Multiset (G → Circle)}
    (hs : t.β = b₁ ::ₘ b₂ ::ₘ rest) (hne : b₁ ≠ b₂) :
    ∃ (t₁ t₂ : Thm52.Sym G n) (Hb : Subgroup G), B2Ctx t t₁ t₂ b₁ b₂ rest Hb := by
  have hb₁ : b₁ ∈ t.β := by rw [hs]; simp
  have hb₂ : b₂ ∈ t.β := by rw [hs]; simp
  have hr : ∀ c ∈ rest, c ∈ t.β := fun c hc => by rw [hs]; simp [hc]
  have c₁ := t.isChr b₁ hb₁
  have c₂ := t.isChr b₂ hb₂
  have hn₁ : b₁ * b₂⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  have hn₂ : b₂ * b₁⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h).symm
  have hcard : Multiset.card t.β = Multiset.card rest + 2 := by rw [hs]; simp
  let t₁ : Thm52.Sym G n := symWithβ t ((b₁ * b₂⁻¹) ::ₘ b₂ ::ₘ rest)
    (fun b hb => by
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact c₁.mul' c₂.inv'
      · rcases Multiset.mem_cons.mp hb with rfl | hb
        · exact c₂
        · exact t.isChr b (hr b hb))
    (fun b hb => by
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact hn₁
      · rcases Multiset.mem_cons.mp hb with rfl | hb
        · exact t.ne_one b hb₂
        · exact t.ne_one b (hr b hb))
    (by simp) (by have := t.card_le; simp; omega)
    (fun x hx hk => t.gen x hx (fun b hb => by
      rw [hs] at hb
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · have h1 := hk (b * b₂⁻¹) (by simp)
        have h2 := hk b₂ (by simp)
        simp only [Pi.mul_apply, Pi.inv_apply, h2, inv_one, mul_one] at h1
        simpa using h1
      · rcases Multiset.mem_cons.mp hb with rfl | hb
        · exact hk b (by simp)
        · exact hk b (by simp [hb])))
  let t₂ : Thm52.Sym G n := symWithβ t (b₁ ::ₘ (b₂ * b₁⁻¹) ::ₘ rest)
    (fun b hb => by
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact c₁
      · rcases Multiset.mem_cons.mp hb with rfl | hb
        · exact c₂.mul' c₁.inv'
        · exact t.isChr b (hr b hb))
    (fun b hb => by
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact t.ne_one b hb₁
      · rcases Multiset.mem_cons.mp hb with rfl | hb
        · exact hn₂
        · exact t.ne_one b (hr b hb))
    (by simp) (by have := t.card_le; simp; omega)
    (fun x hx hk => t.gen x hx (fun b hb => by
      rw [hs] at hb
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact hk b (by simp)
      · rcases Multiset.mem_cons.mp hb with rfl | hb
        · have h1 := hk (b * b₁⁻¹) (by simp)
          have h2 := hk b₁ (by simp)
          simp only [Pi.mul_apply, Pi.inv_apply, h2, inv_one, mul_one] at h1
          simpa using h1
        · exact hk b (by simp [hb])))
  exact ⟨t₁, t₂, eqSub t.H b₁ b₂ c₁ c₂, ⟨hne, hs, rfl, rfl, rfl, rfl, rfl, rfl, fun x => Iff.rfl⟩⟩

/-- **REVIEW (4.1), abstract side.**  If `t.β = b ::ₘ b ::ₘ rest` then `t' = (H, Y, b ::ₘ rest)` is a symbol. -/
theorem exists_eqSym (t : Thm52.Sym G n) {b : G → Circle} {rest : Multiset (G → Circle)}
    (hs : t.β = b ::ₘ b ::ₘ rest) :
    ∃ t' : Thm52.Sym G n, t'.H = t.H ∧ t'.Y = t.Y ∧ t'.β = b ::ₘ rest := by
  have hb : b ∈ t.β := by rw [hs]; simp
  have hr : ∀ c ∈ rest, c ∈ t.β := fun c hc => by rw [hs]; simp [hc]
  refine ⟨symWithβ t (b ::ₘ rest) (fun c hc => ?_) (fun c hc => ?_) (by simp) (by have := t.card_le; rw [hs] at this; simp at this ⊢; omega) (fun x hx hk => ?_), rfl, rfl, rfl⟩
  · rcases Multiset.mem_cons.mp hc with rfl | hc
    · exact t.isChr c hb
    · exact t.isChr c (hr c hc)
  · rcases Multiset.mem_cons.mp hc with rfl | hc
    · exact t.ne_one c hb
    · exact t.ne_one c (hr c hc)
  · refine t.gen x hx (fun c hc => ?_)
    rw [hs] at hc
    rcases Multiset.mem_cons.mp hc with rfl | hc
    · exact hk c (by simp)
    · rcases Multiset.mem_cons.mp hc with rfl | hc
      · exact hk c (by simp)
      · exact hk c (by simp [hc])

end Abstract

end SNFCert.Roadmap.RelBridge
