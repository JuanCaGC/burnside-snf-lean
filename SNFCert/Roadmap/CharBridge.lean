import Mathlib
import SNFCert.BC.SymbolFacts
import SNFCert.BC.Groups
import SNFCert.Roadmap.LemmaB

namespace SNFCert.Roadmap.CharBridge

open SNFCert.BC SNFCert.Roadmap.Thm52

/-! ## 1. The root of unity `ζ_D` in `Circle` -/

noncomputable def zeta (D : ℕ) : Circle := Circle.exp (2 * Real.pi / D)

theorem coe_zeta (D : ℕ) : (zeta D : ℂ) = Complex.exp (2 * Real.pi * Complex.I / D) := by
  unfold zeta
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem isPrimitiveRoot_zeta {D : ℕ} (hD : 0 < D) : IsPrimitiveRoot (zeta D : ℂ) D := by
  rw [coe_zeta]
  exact Complex.isPrimitiveRoot_exp D hD.ne'

theorem orderOf_zeta {D : ℕ} (hD : 0 < D) : orderOf (zeta D) = D := by
  have h := (isPrimitiveRoot_zeta hD).eq_orderOf
  have h2 : orderOf (zeta D : ℂ) = orderOf (zeta D) :=
    orderOf_injective Circle.coeHom Circle.coe_injective (zeta D)
  rw [h2] at h
  exact h.symm

theorem zeta_pow_eq_iff {D : ℕ} (hD : 0 < D) (a b : ℕ) :
    zeta D ^ a = zeta D ^ b ↔ a % D = b % D := by
  rw [pow_eq_pow_iff_modEq, orderOf_zeta hD]
  rfl

theorem zeta_pow_mod {D : ℕ} (hD : 0 < D) (a : ℕ) : zeta D ^ (a % D) = zeta D ^ a := by
  rw [zeta_pow_eq_iff hD, Nat.mod_mod]

theorem zeta_pow_add {D : ℕ} (hD : 0 < D) (a b : ℕ) :
    zeta D ^ ((a + b) % D) = zeta D ^ a * zeta D ^ b := by
  rw [zeta_pow_mod hD, pow_add]

theorem exists_zeta_pow {D : ℕ} (hD : 0 < D) {z : Circle} (h : z ^ D = 1) :
    ∃ k < D, z = zeta D ^ k := by
  have : NeZero D := ⟨hD.ne'⟩
  have hz : (z : ℂ) ^ D = 1 := by rw [← Circle.coe_pow, h]; simp
  obtain ⟨k, hk, hk'⟩ := (isPrimitiveRoot_zeta hD).eq_pow_of_pow_eq_one hz
  refine ⟨k, hk, Circle.coe_injective ?_⟩
  rw [Circle.coe_pow]
  exact hk'.symm

/-! ## 2. Table-level facts: subgroup lists, table powers, orders, exponent -/

/-- `H` is (the index list of) a subgroup of the table `T`: duplicate free, in range, closed under the
table multiplication, containing the identity. -/
structure IsSubList (T : GTab) (H : List ℕ) : Prop where
  nodup : H.Nodup
  lt : ∀ x ∈ H, x < T.size
  mul_mem : ∀ a ∈ H, ∀ b ∈ H, T.mul a b ∈ H
  one_mem : T.one ∈ H

/-- `x^k` computed in the table. -/
def tpow (T : GTab) (x : ℕ) : ℕ → ℕ
  | 0 => T.one
  | k + 1 => T.mul (tpow T x k) x

theorem tpow_mem {T : GTab} {H : List ℕ} (hH : IsSubList T H) {x : ℕ} (hx : x ∈ H) :
    ∀ k, tpow T x k ∈ H := by
  intro k
  induction k with
  | zero => exact hH.one_mem
  | succ k ih => exact hH.mul_mem _ ih _ hx

theorem hom_one {T : GTab} (hT : T.IsGroupTab) {H : List ℕ} (hH : IsSubList T H) {D : ℕ} (v : ℕ → ℕ)
    (hv : ∀ x ∈ H, v x < D) (hhom : ∀ a ∈ H, ∀ b ∈ H, v (T.mul a b) = (v a + v b) % D) :
    v T.one = 0 := by
  have h := hhom _ hH.one_mem _ hH.one_mem
  rw [hT.one_mul _ (hH.lt _ hH.one_mem)] at h
  have hlt := hv _ hH.one_mem
  generalize v T.one = a at h hlt
  have hD : 0 < D := by omega
  by_cases hc : a + a < D
  · rw [Nat.mod_eq_of_lt hc] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem hom_tpow {T : GTab} (hT : T.IsGroupTab) {H : List ℕ} (hH : IsSubList T H) {D : ℕ} (v : ℕ → ℕ)
    (hv : ∀ x ∈ H, v x < D) (hhom : ∀ a ∈ H, ∀ b ∈ H, v (T.mul a b) = (v a + v b) % D)
    {x : ℕ} (hx : x ∈ H) : ∀ k, v (tpow T x k) = (k * v x) % D := by
  intro k
  induction k with
  | zero => simp [tpow, hom_one hT hH v hv hhom]
  | succ k ih =>
    simp only [tpow]
    rw [hhom _ (tpow_mem hH hx k) _ hx, ih, Nat.mod_add_mod, Nat.succ_mul]

theorem orderAux_spec (T : GTab) (x : ℕ) :
    ∀ (fuel cur k : ℕ), cur = tpow T x k → (∃ m, k ≤ m ∧ m ≤ k + fuel ∧ tpow T x m = T.one) →
      tpow T x (T.orderAux x fuel cur k) = T.one := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur k _ ⟨m, h1, h2, h3⟩
    have : m = k := by omega
    subst this
    simpa [GTab.orderAux] using h3
  | succ fuel ih =>
    intro cur k hcur ⟨m, h1, h2, h3⟩
    simp only [GTab.orderAux]
    by_cases hc : (cur == T.one) = true
    · simp only [hc, ↓reduceIte]
      rw [beq_iff_eq] at hc
      rw [← hcur]; exact hc
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hne : cur ≠ T.one := by simpa using hc
      have hmk : m ≠ k := by
        rintro rfl; exact hne (hcur.trans h3)
      refine ih _ _ (by rw [hcur]; rfl) ⟨m, by omega, by omega, h3⟩

/-- The table order `T.order x` of an element of a group table is a genuine exponent of `x`:
`x ^ (order x) = 1`, provided that some exponent `1 ≤ m ≤ |G|` kills `x` (true in a finite group:
`m = orderOf x ≤ |G|`; this is where the fuel `|G|` of `orderAux` is justified). -/
theorem order_spec {T : GTab} (hT : T.IsGroupTab) {x : ℕ} (hx : x < T.size)
    (hm : ∃ m, 1 ≤ m ∧ m ≤ T.size ∧ tpow T x m = T.one) : tpow T x (T.order x) = T.one := by
  obtain ⟨m, h1, h2, h3⟩ := hm
  refine orderAux_spec T x T.size x 1 ?_ ⟨m, h1, by omega, h3⟩
  simp [tpow, hT.one_mul x hx]

theorem dvd_foldl_lcm (f : ℕ → ℕ) : ∀ (l : List ℕ) (d : ℕ),
    d ∣ l.foldl (fun d i => Nat.lcm d (f i)) d ∧
      ∀ x ∈ l, f x ∣ l.foldl (fun d i => Nat.lcm d (f i)) d := by
  intro l
  induction l with
  | nil => intro d; simp
  | cons i t ih =>
    intro d
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (Nat.lcm d (f i))
    refine ⟨(Nat.dvd_lcm_left d (f i)).trans h1, ?_⟩
    rintro x (rfl | hx)
    · exact (Nat.dvd_lcm_right d (f x)).trans h1
    · exact h2 x hx

/-- Every element order divides the exponent. -/
theorem order_dvd_exponent (T : GTab) {x : ℕ} (hx : x < T.size) : T.order x ∣ T.exponent := by
  unfold GTab.exponent
  exact (dvd_foldl_lcm T.order T.elems 1).2 x (by simpa [GTab.elems] using hx)

/-! ## 3. The enumeration `T.chars` is complete (table level) -/

theorem reach_nil {T : GTab} {x : ℕ} (h : T.Reach [] x) : x = T.one := by
  cases h with
  | one => rfl
  | step _ hg => simp at hg

theorem Reach.mono {T : GTab} {l l' : List ℕ} (hl : ∀ g ∈ l, g ∈ l') {x : ℕ} (h : T.Reach l x) :
    T.Reach l' x := by
  induction h with
  | one => exact GTab.Reach.one
  | step _ hg ih => exact GTab.Reach.step ih (hl _ hg)

theorem mem_closure_iff_reach {T : GTab} (hT : T.IsGroupTab) {gens : List ℕ}
    (hg : ∀ g ∈ gens, g < T.size) (x : ℕ) : x ∈ T.closure gens ↔ T.Reach gens x := by
  obtain ⟨-, hone, hR, hclosed⟩ := closure_go_spec T hT gens hg T.size [T.one] (List.nodup_singleton _)
    (by intro x hx; simp at hx; subst hx; exact GTab.Reach.one) (by simp) (by simp)
  have hC : T.closure gens = GTab.closure.go T gens T.size [T.one] := rfl
  rw [hC]
  refine ⟨hR x, fun h => ?_⟩
  induction h with
  | one => exact hone
  | step _ hgm ih => exact hclosed _ ih _ hgm

/-- One step of the fold in `greedyGens`. -/
def gstep (T : GTab) (acc : List ℕ × List ℕ) (h : ℕ) : List ℕ × List ℕ :=
  if acc.2.contains h then acc else (acc.1 ++ [h], T.closure (acc.1 ++ [h]))

theorem greedyGens_eq (T : GTab) (H : List ℕ) :
    T.greedyGens H = (H.foldl (gstep T) ([], [T.one])).1 := rfl

theorem greedy_fold (T : GTab) (hT : T.IsGroupTab) (H : List ℕ) (hH : ∀ x ∈ H, x < T.size) :
    ∀ (L : List ℕ) (acc : List ℕ × List ℕ), (∀ x ∈ L, x ∈ H) → (∀ g ∈ acc.1, g ∈ H) →
      (∀ x, x ∈ acc.2 ↔ T.Reach acc.1 x) →
      (∀ g ∈ (L.foldl (gstep T) acc).1, g ∈ H) ∧
      (∀ x, x ∈ (L.foldl (gstep T) acc).2 ↔ T.Reach (L.foldl (gstep T) acc).1 x) ∧
      (∀ x ∈ acc.2, x ∈ (L.foldl (gstep T) acc).2) ∧ ∀ h ∈ L, h ∈ (L.foldl (gstep T) acc).2 := by
  intro L
  induction L with
  | nil => intro acc _ h1 h2; exact ⟨h1, h2, fun x hx => hx, by simp⟩
  | cons h t ih =>
    intro acc hL h1 h2
    have hhH : h ∈ H := hL h List.mem_cons_self
    have hstep : (∀ g ∈ (gstep T acc h).1, g ∈ H) ∧ (∀ x, x ∈ (gstep T acc h).2 ↔ T.Reach (gstep T acc h).1 x) ∧
        (∀ x ∈ acc.2, x ∈ (gstep T acc h).2) ∧ h ∈ (gstep T acc h).2 := by
      unfold gstep
      by_cases hc : acc.2.contains h = true
      · simp only [hc, ↓reduceIte]
        exact ⟨h1, h2, fun x hx => hx, List.contains_iff_mem.mp hc⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hlt : ∀ g ∈ acc.1 ++ [h], g < T.size := by
          intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · exact hH _ (h1 g hg)
          · simp at hg; subst hg; exact hH _ hhH
        refine ⟨?_, fun x => mem_closure_iff_reach hT hlt x, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · exact h1 g hg
          · simp at hg; subst hg; exact hhH
        · intro x hx
          rw [mem_closure_iff_reach hT hlt]
          exact Reach.mono (fun g hg => List.mem_append_left _ hg) ((h2 x).mp hx)
        · rw [mem_closure_iff_reach hT hlt]
          have := GTab.Reach.step (T := T) (gens := acc.1 ++ [h]) GTab.Reach.one
            (List.mem_append_right _ (List.mem_singleton_self h))
          rwa [hT.one_mul _ (hH _ hhH)] at this
    obtain ⟨a1, a2, a3, a4⟩ := hstep
    simp only [List.foldl_cons]
    obtain ⟨b1, b2, b3, b4⟩ := ih (gstep T acc h) (fun x hx => hL x (List.mem_cons_of_mem _ hx)) a1 a2
    refine ⟨b1, b2, fun x hx => b3 x (a3 x hx), ?_⟩
    intro h' hh'
    rcases List.mem_cons.mp hh' with rfl | hh'
    · exact b3 _ a4
    · exact b4 _ hh'

theorem greedyGens_spec (T : GTab) (hT : T.IsGroupTab) (H : List ℕ) (hH : ∀ x ∈ H, x < T.size) :
    (∀ g ∈ T.greedyGens H, g ∈ H) ∧ ∀ h ∈ H, T.Reach (T.greedyGens H) h := by
  obtain ⟨b1, b2, -, b4⟩ := greedy_fold T hT H hH H ([], [T.one]) (fun x hx => hx) (by simp)
    (by
      intro x
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact GTab.Reach.one
      · exact reach_nil)
  rw [greedyGens_eq]
  exact ⟨b1, fun h hh => (b2 h).mp (b4 h hh)⟩

end SNFCert.Roadmap.CharBridge
