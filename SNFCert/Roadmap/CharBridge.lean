import Mathlib
import SNFCert.BC.SymbolFacts
import SNFCert.BC.Groups
import SNFCert.Roadmap.LemmaB
import SNFCert.Roadmap.Pontryagin

/-!
# B3 — the character bridge: model characters (`ℤ/D`-valued lists) ↔ homomorphisms `H → Circle`

The executable model (`SNFCert/BC/Char.lean`) stores a character of an abelian subgroup `H` (a sorted index list)
as the list of its values in `ℕ` mod `D`, `D = T.exponent`, and enumerates them with `T.chars D H`.  The paper and R7's
abstract proof of Theorem 5.2 (`Thm52Sym.lean`) use `G → Circle` extended by `1` (`IsChr`).  This file proves the
dictionary, **for the table `E.tab` of an arbitrary enumerated finite group** `E : GroupEnum G`:

* `toCircle E D H χ : G → Circle`  (`exp(2πi χ(g)/D)` on `H`, `1` off `H`);
* (a) `toCircle_isChr`        : an `isHom` list gives an `IsChr` function;
* (b) `toCircle_injective`    : `toCircle χ = toCircle χ'` ⇒ `χ = χ'` (for `isHom` lists, in particular `chars`);
* (c) `toCircle_surjective`   : every `IsChr Hs b` is `toCircle χ` for some `χ ∈ T.chars T.exponent H`
  (**completeness of `T.chars`**, via `map_mem_chars`: it analyses `greedyGens`, `valueTuples`, `extendVals`);
* `card_chars_eq_length`      : `abelian H` ⇒ `#(T.chars D H) = |H|` as a *set* (via B1's `|Hom(H,Circle)| = |H|`);
* `chars_bridge`              : (a)(b)(c) for every `H ∈ T.subgroups` (the Lean subgroup `Hs` is produced);
* `s3_chars_count`, `c3_chars_count`: kernel-checked instances.

`IsListOf E H Hs` is the REVIEW'd link between an index list `H` and a Lean subgroup `Hs`.  What is *not* here:
that every subgroup of `G` occurs in `T.subgroups` (task B4).  All statements are PROVED (axioms at the end).
-/

namespace SNFCert.Roadmap.CharBridge

open SNFCert.BC SNFCert.Roadmap.Thm52

/-! ## 1. The root of unity `ζ_D` in `Circle` -/

/-- **REVIEW:** `ζ_D = exp(2πi / D) ∈ Circle`.  A model value `k` (an element of `ℤ/D`) stands for `ζ_D ^ k`
(= `exp(2πi k / D)`); this is the identification `ℤ/D ≅ μ_D` fixed by the choice of this generator. -/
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

/-! ### `extendVals` -/

/-- One breadth-first round of `extendVals.go` (verbatim). -/
def stepA (T : GTab) (D : ℕ) (gv : List (ℕ × ℕ)) (asg : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (asg.flatMap fun p => gv.map fun q => (T.mul p.1 q.1, (p.2 + q.2) % D)).foldl
    (fun acc p => if acc.any (fun a => a.1 == p.1) then acc else acc ++ [p]) asg

theorem go_succ (T : GTab) (D : ℕ) (gv : List (ℕ × ℕ)) (f : ℕ) (asg : List (ℕ × ℕ)) :
    GTab.extendVals.go T D gv (f + 1) asg = GTab.extendVals.go T D gv f (stepA T D gv asg) := rfl

theorem go_zero (T : GTab) (D : ℕ) (gv : List (ℕ × ℕ)) (asg : List (ℕ × ℕ)) :
    GTab.extendVals.go T D gv 0 asg = asg := rfl

theorem dedup_fold (L : List (ℕ × ℕ)) : ∀ acc : List (ℕ × ℕ),
    ∃ extra, L.foldl (fun acc p => if acc.any (fun a => a.1 == p.1) then acc else acc ++ [p]) acc
        = acc ++ extra ∧ (∀ e ∈ extra, e ∈ L) ∧ (∀ q ∈ L, ∃ p ∈ acc ++ extra, p.1 = q.1) ∧
      ((acc.map Prod.fst).Nodup → ((acc ++ extra).map Prod.fst).Nodup) := by
  induction L with
  | nil => intro acc; exact ⟨[], by simp⟩
  | cons q t ih =>
    intro acc
    simp only [List.foldl_cons]
    by_cases hc : (acc.any (fun a => a.1 == q.1)) = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨extra, h1, h2, h3, h4⟩ := ih acc
      refine ⟨extra, h1, fun e he => List.mem_cons_of_mem _ (h2 e he), ?_, h4⟩
      intro q' hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · obtain ⟨a, ha, haq⟩ := List.any_eq_true.mp hc
        exact ⟨a, List.mem_append_left _ ha, by simpa using haq⟩
      · exact h3 q' hq'
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨extra, h1, h2, h3, h4⟩ := ih (acc ++ [q])
      refine ⟨q :: extra, by simpa using h1, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h2 e he)
      · intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact ⟨q', by simp, rfl⟩
        · obtain ⟨p, hp, hpq⟩ := h3 q' hq'
          exact ⟨p, by simpa using hp, hpq⟩
      · intro hnd
        have hfresh : q.1 ∉ acc.map Prod.fst := by
          intro hm
          obtain ⟨a, ha, haq⟩ := List.mem_map.mp hm
          apply hc
          exact List.any_eq_true.mpr ⟨a, ha, by simpa using haq⟩
        have := h4 (by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd, by simp, ?_⟩
          intro a ha b hb
          simp at hb; subst hb
          intro hab; subst hab; exact hfresh ha)
        simpa using this

/-- Structure of one round: it only appends, keeps first components duplicate-free, and every
product `x · g` already has its first component present afterwards. -/
theorem stepA_decomp (T : GTab) (D : ℕ) (gv asg : List (ℕ × ℕ)) :
    ∃ extra, stepA T D gv asg = asg ++ extra ∧
      (∀ e ∈ extra, ∃ x ∈ asg, ∃ q ∈ gv, e = (T.mul x.1 q.1, (x.2 + q.2) % D)) ∧
      (∀ p ∈ asg, ∀ q ∈ gv, ∃ p' ∈ asg ++ extra, p'.1 = T.mul p.1 q.1) ∧
      ((asg.map Prod.fst).Nodup → ((asg ++ extra).map Prod.fst).Nodup) := by
  obtain ⟨extra, h1, h2, h3, h4⟩ := dedup_fold
    (asg.flatMap fun p => gv.map fun q => (T.mul p.1 q.1, (p.2 + q.2) % D)) asg
  refine ⟨extra, h1, ?_, ?_, h4⟩
  · intro e he
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp (h2 e he)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact ⟨x, hx, q, hq, rfl⟩
  · intro p hp q hq
    exact h3 _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)

theorem go_fix (T : GTab) (D : ℕ) (gv : List (ℕ × ℕ)) (asg : List (ℕ × ℕ))
    (h : stepA T D gv asg = asg) : ∀ f, GTab.extendVals.go T D gv f asg = asg := by
  intro f
  induction f with
  | zero => rfl
  | succ f ih => rw [go_succ, h]; exact ih

/-- The invariant of the assignment during `extendVals`: first components are distinct, lie in `H`, and
the value of `x` is `v x`. -/
def AsgInv (H : List ℕ) (v : ℕ → ℕ) (asg : List (ℕ × ℕ)) : Prop :=
  (asg.map Prod.fst).Nodup ∧ ∀ p ∈ asg, p.1 ∈ H ∧ p.2 = v p.1

theorem stepA_inv {T : GTab} {D : ℕ} {H : List ℕ} (hH : IsSubList T H) (v : ℕ → ℕ)
    (hhom : ∀ a ∈ H, ∀ b ∈ H, v (T.mul a b) = (v a + v b) % D)
    {gv : List (ℕ × ℕ)} (hgv : ∀ q ∈ gv, q.1 ∈ H ∧ q.2 = v q.1) {asg : List (ℕ × ℕ)}
    (hI : AsgInv H v asg) : AsgInv H v (stepA T D gv asg) := by
  obtain ⟨extra, h1, h2, -, h4⟩ := stepA_decomp T D gv asg
  rw [h1]
  refine ⟨h4 hI.1, ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hI.2 p hp
  · obtain ⟨x, hx, q, hq, rfl⟩ := h2 p hp
    obtain ⟨hx1, hx2⟩ := hI.2 x hx
    obtain ⟨hq1, hq2⟩ := hgv q hq
    refine ⟨hH.mul_mem _ hx1 _ hq1, ?_⟩
    simp only
    rw [hhom _ hx1 _ hq1, hx2, hq2]

theorem go_inv {T : GTab} {D : ℕ} {H : List ℕ} (hH : IsSubList T H) (v : ℕ → ℕ)
    (hhom : ∀ a ∈ H, ∀ b ∈ H, v (T.mul a b) = (v a + v b) % D)
    {gv : List (ℕ × ℕ)} (hgv : ∀ q ∈ gv, q.1 ∈ H ∧ q.2 = v q.1) :
    ∀ (f : ℕ) (asg : List (ℕ × ℕ)), AsgInv H v asg → AsgInv H v (GTab.extendVals.go T D gv f asg) := by
  intro f
  induction f with
  | zero => intro asg h; exact h
  | succ f ih => intro asg h; rw [go_succ]; exact ih _ (stepA_inv hH v hhom hgv h)

theorem go_closed {T : GTab} {D : ℕ} {H : List ℕ} (hH : IsSubList T H) (v : ℕ → ℕ)
    (hhom : ∀ a ∈ H, ∀ b ∈ H, v (T.mul a b) = (v a + v b) % D)
    {gv : List (ℕ × ℕ)} (hgv : ∀ q ∈ gv, q.1 ∈ H ∧ q.2 = v q.1) :
    ∀ (f : ℕ) (asg : List (ℕ × ℕ)), AsgInv H v asg → H.length ≤ asg.length + f →
      (∀ p ∈ asg, p ∈ GTab.extendVals.go T D gv f asg) ∧
      ∀ p ∈ GTab.extendVals.go T D gv f asg, ∀ q ∈ gv,
        ∃ p' ∈ GTab.extendVals.go T D gv f asg, p'.1 = T.mul p.1 q.1 := by
  intro f
  induction f with
  | zero =>
    intro asg hI hlen
    refine ⟨fun p hp => hp, ?_⟩
    intro p hp q hq
    rw [go_zero] at hp ⊢
    have hsub : ∀ x ∈ asg.map Prod.fst, x ∈ H := by
      intro x hx
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hx
      exact (hI.2 p' hp').1
    have hle : (asg.map Prod.fst).length ≤ H.length := (List.Nodup.subperm hI.1 hsub).length_le
    have hall := subset_of_length_eq hI.1 hH.nodup hsub (by simp at hle ⊢; omega)
    have hm : T.mul p.1 q.1 ∈ H := hH.mul_mem _ (hI.2 p hp).1 _ (hgv q hq).1
    obtain ⟨p', hp', hp'1⟩ := List.mem_map.mp (hall _ hm)
    exact ⟨p', hp', hp'1⟩
  | succ f ih =>
    intro asg hI hlen
    rw [go_succ]
    obtain ⟨extra, h1, -, h3, h4⟩ := stepA_decomp T D gv asg
    by_cases hl : extra = []
    · have hfix : stepA T D gv asg = asg := by rw [h1, hl]; simp
      rw [hfix, go_fix T D gv asg hfix]
      refine ⟨fun p hp => hp, ?_⟩
      intro p hp q hq
      obtain ⟨p', hp', e⟩ := h3 p hp q hq
      rw [hl] at hp'
      exact ⟨p', by simpa using hp', e⟩
    · have hpos : 0 < extra.length := List.length_pos_iff.mpr hl
      obtain ⟨c1, c2⟩ := ih (stepA T D gv asg) (stepA_inv hH v hhom hgv hI)
        (by rw [h1]; simp only [List.length_append]; omega)
      refine ⟨fun p hp => c1 p (by rw [h1]; exact List.mem_append_left _ hp), c2⟩

theorem mem_zip_map_self (gs : List ℕ) (v : ℕ → ℕ) :
    ∀ q ∈ gs.zip (gs.map v), ∃ g ∈ gs, q = (g, v g) := by
  induction gs with
  | nil => simp
  | cons g t ih =>
    intro q hq
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨g, List.mem_cons_self, rfl⟩
    · obtain ⟨g', hg', rfl⟩ := ih q hq
      exact ⟨g', List.mem_cons_of_mem _ hg', rfl⟩

theorem mem_zip_map_self' (gs : List ℕ) (v : ℕ → ℕ) : ∀ g ∈ gs, (g, v g) ∈ gs.zip (gs.map v) := by
  induction gs with
  | nil => simp
  | cons g t ih =>
    intro g' hg'
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact Or.inl rfl
    · exact Or.inr (ih g' hg')

/-- **`extendVals` computes the values of a homomorphism.**  If `v` is a homomorphism on the subgroup
`H` (values `< D`, additive mod `D`), the generators `gs` generate `H` (every `h ∈ H` is `Reach`able),
then extending `g ↦ v g` breadth-first returns exactly `v` on every element of `H`. -/
theorem extendVals_eq {T : GTab} (hT : T.IsGroupTab) {D : ℕ} {H : List ℕ} (hH : IsSubList T H)
    (gs : List ℕ) (hgs : ∀ g ∈ gs, g ∈ H) (hreach : ∀ h ∈ H, T.Reach gs h) (v : ℕ → ℕ)
    (hv : ∀ x ∈ H, v x < D) (hhom : ∀ a ∈ H, ∀ b ∈ H, v (T.mul a b) = (v a + v b) % D) :
    T.extendVals D gs (gs.map v) H = H.map fun h => some (v h) := by
  have hgv : ∀ q ∈ gs.zip (gs.map v), q.1 ∈ H ∧ q.2 = v q.1 := by
    intro q hq
    obtain ⟨g, hg, rfl⟩ := mem_zip_map_self gs v q hq
    exact ⟨hgs g hg, rfl⟩
  have hI0 : AsgInv H v [(T.one, 0)] := by
    refine ⟨by simp, ?_⟩
    intro p hp
    simp at hp; subst hp
    exact ⟨hH.one_mem, (hom_one hT hH v hv hhom).symm⟩
  have hInv := go_inv hH v hhom hgv H.length _ hI0
  obtain ⟨hmem, hclosed⟩ := go_closed hH v hhom hgv H.length _ hI0 (by simp)
  have hcover : ∀ x, T.Reach gs x → ∃ p ∈ GTab.extendVals.go T D (gs.zip (gs.map v)) H.length [(T.one, 0)],
      p.1 = x := by
    intro x hx
    induction hx with
    | one => exact ⟨(T.one, 0), hmem _ (by simp), rfl⟩
    | step _ hg ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      obtain ⟨p', hp', e⟩ := hclosed p hp _ (mem_zip_map_self' gs v _ hg)
      exact ⟨p', hp', e⟩
  unfold GTab.extendVals
  apply List.map_congr_left
  intro h hh
  obtain ⟨p, hp, hph⟩ := hcover h (hreach h hh)
  have hfind : ∃ p', (GTab.extendVals.go T D (gs.zip (gs.map v)) H.length [(T.one, 0)]).find?
      (fun p => p.1 == h) = some p' := by
    cases hf : (GTab.extendVals.go T D (gs.zip (gs.map v)) H.length [(T.one, 0)]).find? (fun p => p.1 == h) with
    | some p' => exact ⟨p', rfl⟩
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simpa using hph) (by simpa using hf p hp)
  obtain ⟨p', hp'⟩ := hfind
  have hp'mem := List.mem_of_find?_eq_some hp'
  have hp'eq : p'.1 = h := by simpa using List.find?_some hp'
  have := (hInv.2 p' hp'mem).2
  rw [hp']
  simp only [Option.map_some, this, hp'eq]

/-! ### `valueTuples`, `isHom`, and the membership chain of `chars` -/

theorem valueTuples_fold (T : GTab) (D : ℕ) (v : ℕ → ℕ) :
    ∀ (gs : List ℕ) (acc : List (List ℕ)) (t : List ℕ), t ∈ acc →
      (∀ g ∈ gs, v g < D ∧ (T.order g * v g) % D = 0) →
      t ++ gs.map v ∈ gs.foldl (fun acc g =>
        acc.flatMap fun t =>
          ((List.range D).filter fun v => (T.order g * v) % D == 0).map fun v => t ++ [v]) acc := by
  intro gs
  induction gs with
  | nil => intro acc t ht _; simpa using ht
  | cons g gs ih =>
    intro acc t ht hg
    simp only [List.foldl_cons, List.map_cons]
    have hg' := hg g List.mem_cons_self
    have := ih (acc.flatMap fun t =>
        ((List.range D).filter fun v => (T.order g * v) % D == 0).map fun v => t ++ [v])
      (t ++ [v g]) (by
        refine List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨v g, ?_, rfl⟩⟩
        simp only [List.mem_filter, List.mem_range, beq_iff_eq]
        exact ⟨hg'.1, hg'.2⟩) (fun g' hg'' => hg g' (List.mem_cons_of_mem _ hg''))
    simpa using this

theorem valueTuples_mem (T : GTab) (D : ℕ) (gs : List ℕ) (v : ℕ → ℕ)
    (h : ∀ g ∈ gs, v g < D ∧ (T.order g * v g) % D = 0) : gs.map v ∈ T.valueTuples D gs := by
  have := valueTuples_fold T D v gs [[]] [] (by simp) h
  simpa [GTab.valueTuples] using this

theorem mem_dedupAdj_of_mem {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) (h : x ∈ l) :
    x ∈ dedupAdj l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simpa [dedupAdj] using h
    | cons b t' =>
      unfold dedupAdj
      by_cases hab : (a == b) = true
      · simp only [hab, ↓reduceIte]
        have hab' : a = b := beq_iff_eq.mp hab
        subst hab'
        apply ih
        simpa using h
      · simp only [hab, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (ih h)

theorem isHom_iff (T : GTab) (D : ℕ) (H : List ℕ) (χ : Chr) :
    T.isHom D H χ = true ↔ χ.length = H.length ∧ (∀ x ∈ χ, x < D) ∧
      ∀ a ∈ H, ∀ b ∈ H, Chr.val H χ (T.mul a b) = (Chr.val H χ a + Chr.val H χ b) % D := by
  unfold GTab.isHom
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, and_assoc]

theorem val_map (H : List ℕ) (v : ℕ → ℕ) {x : ℕ} (hx : x ∈ H) : Chr.val H (H.map v) x = v x := by
  have hlt : H.idxOf x < H.length := List.idxOf_lt_length_iff.mpr hx
  simp [Chr.val, posOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
    List.getElem_idxOf hlt]

/-- Two value lists of the right length that agree at every element of the (duplicate-free) list `H`
are equal. -/
theorem chr_ext {H : List ℕ} (hH : H.Nodup) {χ χ' : Chr} (hl : χ.length = H.length)
    (hl' : χ'.length = H.length) (h : ∀ x ∈ H, Chr.val H χ x = Chr.val H χ' x) : χ = χ' := by
  refine List.ext_getElem (hl.trans hl'.symm) fun i h1 h2 => ?_
  have hi : i < H.length := hl ▸ h1
  have := h H[i] (List.getElem_mem hi)
  simp only [Chr.val, posOf, hH.idxOf_getElem i hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
  simpa using this

theorem isHom_map {T : GTab} {D : ℕ} {H : List ℕ} (hH : IsSubList T H) (v : ℕ → ℕ)
    (hv : ∀ x ∈ H, v x < D) (hhom : ∀ a ∈ H, ∀ b ∈ H, v (T.mul a b) = (v a + v b) % D) :
    T.isHom D H (H.map v) = true := by
  rw [isHom_iff]
  refine ⟨by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hv y hy
  · intro a ha b hb
    rw [val_map H v (hH.mul_mem a ha b hb), val_map H v ha, val_map H v hb]
    exact hhom a ha b hb

/-- **Completeness of `T.chars`, table level.**  Let `H` be a subgroup list of a group table, `v` any
homomorphism `H → ℤ/D` (values `< D`, additive mod `D`) such that `x ^ (order x) = 1` in the table for
`x ∈ H` (automatic in a finite group, see `order_spec`).  Then the value list `H.map v` belongs to
`T.chars D H`. -/
theorem map_mem_chars {T : GTab} (hT : T.IsGroupTab) {D : ℕ} {H : List ℕ} (hH : IsSubList T H)
    (v : ℕ → ℕ) (hv : ∀ x ∈ H, v x < D) (hhom : ∀ a ∈ H, ∀ b ∈ H, v (T.mul a b) = (v a + v b) % D)
    (hpow : ∀ x ∈ H, tpow T x (T.order x) = T.one) : H.map v ∈ T.chars D H := by
  obtain ⟨hgs, hreach⟩ := greedyGens_spec T hT H hH.lt
  have hvt := valueTuples_mem T D (T.greedyGens H) v (by
    intro g hg
    refine ⟨hv g (hgs g hg), ?_⟩
    have := hom_tpow hT hH v hv hhom (hgs g hg) (T.order g)
    rw [hpow g (hgs g hg), hom_one hT hH v hv hhom] at this
    exact this.symm)
  have hext := extendVals_eq hT hH _ hgs hreach v hv hhom
  unfold GTab.chars
  dsimp only
  apply mem_dedupAdj_of_mem
  rw [mem_sortBy]
  refine List.mem_filter.mpr ⟨?_, isHom_map hH v hv hhom⟩
  refine List.mem_filterMap.mpr ⟨(T.greedyGens H).map v, hvt, ?_⟩
  simp only [hext]
  simp [List.map_map, Function.comp_def]

/-! ## 4. From the table to the Mathlib group -/

section GroupLayer

variable {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G)

/-- The index of `g` in the enumeration. -/
def idx (g : G) : ℕ := E.els.idxOf g

theorem idx_lt (g : G) : idx E g < E.els.length := List.idxOf_lt_length_iff.mpr (E.complete g)

theorem els_idx (g : G) : E.els[idx E g]'(idx_lt E g) = g := List.getElem_idxOf _

theorem idx_els (i : ℕ) (hi : i < E.els.length) : idx E E.els[i] = i := E.nodup.idxOf_getElem i hi

theorem idx_inj {a b : G} (h : idx E a = idx E b) : a = b := by
  rw [← els_idx E a, ← els_idx E b]
  simp only [h]

theorem idx_mul (a b : G) : E.tab.mul (idx E a) (idx E b) = idx E (a * b) := by
  obtain ⟨h, h'⟩ := E.tab_spec (idx E a) (idx E b) (idx_lt E a) (idx_lt E b)
  simp only [els_idx] at h'
  rw [← h', idx_els E _ h]

theorem idx_one : E.tab.one = idx E 1 := by
  have hT := E.isGroupTab
  have h1 := hT.one_mul (idx E 1) (idx_lt E 1)
  have hone : E.tab.one < E.els.length := hT.one_lt
  have := idx_mul E E.els[E.tab.one] 1
  rw [idx_els E _ hone, mul_one] at this
  rw [h1] at this
  rw [this, idx_els E _ hone]

theorem tpow_idx (g : G) : ∀ k, tpow E.tab (idx E g) k = idx E (g ^ k) := by
  intro k
  induction k with
  | zero => simp [tpow, idx_one]
  | succ k ih => rw [tpow, ih, idx_mul, pow_succ]

theorem exists_pow_eq_one (g : G) : ∃ m, 1 ≤ m ∧ m ≤ E.els.length ∧ g ^ m = 1 := by
  let _ : Fintype G := ⟨E.els.toFinset, by simp [E.complete]⟩
  have hcard : Fintype.card G = E.els.length := by
    show E.els.toFinset.card = _
    exact List.toFinset_card_of_nodup E.nodup
  refine ⟨orderOf g, orderOf_pos g, ?_, pow_orderOf_eq_one g⟩
  rw [← hcard]
  exact orderOf_le_card_univ

/-- In the table of a finite group, `x ^ (order x) = 1` (the fuel `|G|` of `orderAux` suffices). -/
theorem tpow_order {i : ℕ} (hi : i < E.els.length) : tpow E.tab i (E.tab.order i) = E.tab.one := by
  obtain ⟨m, h1, h2, h3⟩ := exists_pow_eq_one E E.els[i]
  refine order_spec E.isGroupTab hi ⟨m, h1, h2, ?_⟩
  have := tpow_idx E E.els[i] m
  rw [idx_els E i hi, h3, ← idx_one] at this
  exact this

/-- `g ^ D = 1` for the exponent `D = T.exponent` of the table. -/
theorem pow_exponent (g : G) : g ^ E.tab.exponent = 1 := by
  have hi := idx_lt E g
  have h := tpow_order E hi
  rw [tpow_idx, idx_one] at h
  have hg : g ^ E.tab.order (idx E g) = 1 := idx_inj E h
  obtain ⟨c, hc⟩ := order_dvd_exponent E.tab (x := idx E g) hi
  rw [hc, pow_mul, hg, one_pow]

/-- **REVIEW:** `H` (a list of indices) *is* the subgroup `Hs` of `G`: `H` is duplicate free, consists of
valid indices, and `g ∈ Hs ↔ index of g ∈ H`.  This is the only link between the Lean subgroups `Hs ≤ G`
(used by `IsChr`, `Sym`) and the index lists of `T.subgroups` (used by the model). -/
structure IsListOf (H : List ℕ) (Hs : Subgroup G) : Prop where
  nodup : H.Nodup
  lt : ∀ x ∈ H, x < E.els.length
  mem_iff : ∀ g : G, g ∈ Hs ↔ idx E g ∈ H

variable {E}

theorem IsListOf.isSubList {H : List ℕ} {Hs : Subgroup G} (h : IsListOf E H Hs) :
    IsSubList E.tab H where
  nodup := h.nodup
  lt := h.lt
  mul_mem := by
    intro a ha b hb
    have hal : a < E.els.length := h.lt a ha
    have hbl : b < E.els.length := h.lt b hb
    have ha' := (h.mem_iff E.els[a]).mpr (by rw [idx_els E a (h.lt a ha)]; exact ha)
    have hb' := (h.mem_iff E.els[b]).mpr (by rw [idx_els E b (h.lt b hb)]; exact hb)
    have := (h.mem_iff _).mp (Hs.mul_mem ha' hb')
    rwa [← idx_mul, idx_els E a (h.lt a ha), idx_els E b (h.lt b hb)] at this
  one_mem := by
    rw [idx_one]; exact (h.mem_iff 1).mp Hs.one_mem

/-- Every list satisfying `IsSubList` is the list of a subgroup of `G`. -/
theorem exists_subgroup_of_isSubList {H : List ℕ} (hH : IsSubList E.tab H) :
    ∃ Hs : Subgroup G, IsListOf E H Hs := by
  have hpow : ∀ g : G, idx E g ∈ H → ∀ k : ℕ, idx E (g ^ k) ∈ H := by
    intro g hg k
    rw [← tpow_idx]
    exact tpow_mem hH hg k
  refine ⟨{ carrier := {g | idx E g ∈ H}
            mul_mem' := ?_
            one_mem' := ?_
            inv_mem' := ?_ }, hH.nodup, hH.lt, fun g => Iff.rfl⟩
  · intro a b ha hb
    show idx E (a * b) ∈ H
    rw [← idx_mul]; exact hH.mul_mem _ ha _ hb
  · show idx E 1 ∈ H
    rw [← idx_one]; exact hH.one_mem
  · intro a ha
    show idx E a⁻¹ ∈ H
    obtain ⟨m, h1, -, h3⟩ := exists_pow_eq_one E a
    have : a⁻¹ = a ^ (m - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel h1, h3]
    rw [this]; exact hpow a ha _

end GroupLayer

/-! ## 5. `toCircle` and the three bridge theorems -/

section Bridge

variable {G : Type} [Group G] [DecidableEq G]

/-- **REVIEW (`toCircle`).**  The function `G → Circle` of a model character.
`H` is the index list of an abelian subgroup (an element of `T.subgroups`), `D` the exponent of `G`, `χ` a value
list on `H` (the model's `Chr`).  Then
`toCircle E D H χ g = exp(2πi · χ(g) / D)` if the index of `g` lies in `H`, and `1` otherwise
(`ζ_D ^ k` with `ζ_D = Circle.exp (2π / D)`, see `zeta`; `χ(g) = Chr.val H χ (idx g)` is the list entry at the
position of `g` in `H`).

*Why a function `G → Circle` extended by `1`:* this is exactly the encoding of characters used by R7
(`IsChr` in `Thm52Sym.lean`: `1` outside the subgroup, multiplicative on it), so `toCircle` composes with
`Sym`, `res`, `Ψ`, `Φ` without casts; restriction is `Set.mulIndicator`, and equality of characters is function
equality. -/
noncomputable def toCircle (E : GroupEnum G) (D : ℕ) (H : List ℕ) (χ : Chr) (g : G) : Circle :=
  if idx E g ∈ H then zeta D ^ Chr.val H χ (idx E g) else 1

theorem val_lt {D : ℕ} (hD : 0 < D) {χ : Chr} (hχ : ∀ x ∈ χ, x < D) (H : List ℕ) (x : ℕ) :
    Chr.val H χ x < D := by
  unfold Chr.val
  rw [List.getD_eq_getElem?_getD]
  cases h : χ[posOf x H]? with
  | none => simpa using hD
  | some a => exact hχ a (List.mem_of_getElem? h)

variable {E : GroupEnum G} {H : List ℕ} {Hs : Subgroup G}

/-- **(a) Soundness (REVIEW).**  A model character (`isHom = true`; in particular every member of
`T.chars D H`) is, via `toCircle`, a character of the subgroup `Hs` in R7's sense (`IsChr`): `1` outside `Hs`,
multiplicative on `Hs`. -/
theorem toCircle_isChr (hL : IsListOf E H Hs) {D : ℕ} (hD : 0 < D) {χ : Chr}
    (hχ : E.tab.isHom D H χ = true) : IsChr Hs (toCircle E D H χ) := by
  obtain ⟨-, -, hhom⟩ := (isHom_iff _ _ _ _).mp hχ
  refine ⟨fun g hg => ?_, fun x hx y hy => ?_⟩
  · have : idx E g ∉ H := fun h => hg ((hL.mem_iff g).mpr h)
    simp [toCircle, this]
  · have hx' := (hL.mem_iff x).mp hx
    have hy' := (hL.mem_iff y).mp hy
    have hxy : idx E (x * y) ∈ H := (hL.mem_iff _).mp (Hs.mul_mem hx hy)
    simp only [toCircle, hx', hy', hxy, ↓reduceIte]
    rw [← idx_mul, hhom _ hx' _ hy', zeta_pow_add hD]

theorem toCircle_isChr_of_mem_chars (hL : IsListOf E H Hs) {χ : Chr}
    (hχ : χ ∈ E.tab.chars E.tab.exponent H) : IsChr Hs (toCircle E E.tab.exponent H χ) :=
  toCircle_isChr hL (exponent_pos _) (isHom_of_mem_chars _ _ _ hχ)

/-- **(b) Injectivity (REVIEW).**  Two model characters (`isHom`, hence of length `|H|` with entries `< D`)
with the same `toCircle` are equal as lists. -/
theorem toCircle_injective (hL : IsListOf E H Hs) {D : ℕ} (hD : 0 < D) {χ χ' : Chr}
    (hχ : E.tab.isHom D H χ = true) (hχ' : E.tab.isHom D H χ' = true)
    (h : toCircle E D H χ = toCircle E D H χ') : χ = χ' := by
  obtain ⟨hl, hlt, -⟩ := (isHom_iff _ _ _ _).mp hχ
  obtain ⟨hl', hlt', -⟩ := (isHom_iff _ _ _ _).mp hχ'
  refine chr_ext hL.nodup hl hl' fun x hx => ?_
  have hxl := hL.lt x hx
  have h1 := congrFun h E.els[x]
  simp only [toCircle, idx_els E x hxl, hx, ↓reduceIte] at h1
  have := (zeta_pow_eq_iff hD _ _).mp h1
  rwa [Nat.mod_eq_of_lt (val_lt hD hlt H x), Nat.mod_eq_of_lt (val_lt hD hlt' H x)] at this

omit [DecidableEq G] in
/-- A character in R7's encoding has `b (g ^ n) = b g ^ n` on the subgroup. -/
theorem isChr_pow {Hs : Subgroup G} {b : G → Circle} (hb : IsChr Hs b) {g : G} (hg : g ∈ Hs) (n : ℕ) :
    b (g ^ n) = b g ^ n := by
  have := hb.hom
  have h := map_pow hb.hom ⟨g, hg⟩ n
  simpa using h

omit [DecidableEq G] in
/-- Restating `exists_zeta_pow` for characters of a subgroup of exponent dividing `D`. -/
theorem isChr_exists_zeta {D : ℕ} (hD : 0 < D) {b : G → Circle} (hb : IsChr Hs b) {g : G} (hg : g ∈ Hs)
    (hgD : g ^ D = 1) : ∃ k < D, b g = zeta D ^ k := by
  apply exists_zeta_pow hD
  rw [← isChr_pow hb hg, hgD]
  have := hb.hom.map_one
  simpa using this

/-- **(c) Completeness (REVIEW).**  Every character `b` of the subgroup `Hs` in R7's encoding (`IsChr Hs b`)
is `toCircle` of a model character in `T.chars T.exponent H`, where `H` is the index list of `Hs`. -/
theorem toCircle_surjective (hL : IsListOf E H Hs) {b : G → Circle} (hb : IsChr Hs b) :
    ∃ χ ∈ E.tab.chars E.tab.exponent H, toCircle E E.tab.exponent H χ = b := by
  classical
  set D := E.tab.exponent with hDdef
  have hD : 0 < D := exponent_pos _
  have hex : ∀ g : G, g ∈ Hs → ∃ k < D, b g = zeta D ^ k :=
    fun g hg => isChr_exists_zeta hD hb hg (pow_exponent E g)
  let kf : G → ℕ := fun g => if h : g ∈ Hs then (hex g h).choose else 0
  have kf_spec : ∀ g (hg : g ∈ Hs), kf g < D ∧ b g = zeta D ^ kf g := by
    intro g hg
    simp only [kf, hg, ↓reduceDIte]
    exact (hex g hg).choose_spec
  let v : ℕ → ℕ := fun i => (E.els[i]?).elim 0 kf
  have v_idx : ∀ g : G, v (idx E g) = kf g := by
    intro g
    simp only [v, List.getElem?_eq_getElem (idx_lt E g), els_idx]
    rfl
  have hmem : ∀ i (hil : i < E.els.length), i ∈ H → E.els[i] ∈ Hs := by
    intro i hil hi
    exact (hL.mem_iff _).mpr (by rw [idx_els E i hil]; exact hi)
  have hv : ∀ x ∈ H, v x < D := by
    intro x hx
    have hxl := hL.lt x hx
    have := v_idx E.els[x]
    rw [idx_els E x hxl] at this
    rw [this]
    exact (kf_spec _ (hmem x hxl hx)).1
  have hhom : ∀ a ∈ H, ∀ c ∈ H, v (E.tab.mul a c) = (v a + v c) % D := by
    intro a ha c hc
    have hal := hL.lt a ha
    have hcl := hL.lt c hc
    have h1 := hmem a hal ha
    have h2 := hmem c hcl hc
    have hm := idx_mul E E.els[a] E.els[c]
    rw [idx_els E a hal, idx_els E c hcl] at hm
    rw [hm, v_idx]
    have e1 := v_idx E.els[a]
    have e2 := v_idx E.els[c]
    rw [idx_els E a hal] at e1
    rw [idx_els E c hcl] at e2
    rw [e1, e2]
    obtain ⟨l1, s1⟩ := kf_spec _ h1
    obtain ⟨l2, s2⟩ := kf_spec _ h2
    obtain ⟨l3, s3⟩ := kf_spec _ (Hs.mul_mem h1 h2)
    have : zeta D ^ kf (E.els[a] * E.els[c]) = zeta D ^ ((kf E.els[a] + kf E.els[c]) % D) := by
      rw [← s3, zeta_pow_add hD, ← s1, ← s2]
      exact hb.2 _ h1 _ h2
    have := (zeta_pow_eq_iff hD _ _).mp this
    rwa [Nat.mod_eq_of_lt l3, Nat.mod_mod] at this
  have hpow : ∀ x ∈ H, tpow E.tab x (E.tab.order x) = E.tab.one :=
    fun x hx => tpow_order E (hL.lt x hx)
  refine ⟨H.map v, map_mem_chars E.isGroupTab hL.isSubList v hv hhom hpow, ?_⟩
  funext g
  by_cases hg : g ∈ Hs
  · have hgH := (hL.mem_iff g).mp hg
    simp only [toCircle, hgH, ↓reduceIte]
    rw [val_map H v hgH, v_idx, ← (kf_spec g hg).2]
  · have : idx E g ∉ H := fun h => hg ((hL.mem_iff g).mpr h)
    simp [toCircle, this, hb.1 g hg]

end Bridge

/-! ## 6. Homomorphism form, counting, and the connection with `T.subgroups` -/

section Hom

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {H : List ℕ} {Hs : Subgroup G}

open scoped Classical in
/-- **REVIEW:** the extension by `1` of a homomorphism `f : Hs →* Circle` to a function `G → Circle`
(R7's encoding `IsChr`). -/
noncomputable def extHom (Hs : Subgroup G) (f : Hs →* Circle) : G → Circle :=
  fun g => if h : g ∈ Hs then f ⟨g, h⟩ else 1

omit [DecidableEq G] in
theorem extHom_isChr (f : Hs →* Circle) : IsChr Hs (extHom Hs f) := by
  refine ⟨fun g hg => by simp [extHom, hg], fun x hx y hy => ?_⟩
  have := f.map_mul ⟨x, hx⟩ ⟨y, hy⟩
  simp only [extHom, hx, hy, Hs.mul_mem hx hy, ↓reduceDIte]
  exact this

omit [DecidableEq G] in
theorem extHom_hom (f : Hs →* Circle) : (extHom_isChr f).hom = f := by
  ext x
  simp [IsChr.hom_apply, extHom, x.2]

/-- **(c), homomorphism form.**  Every homomorphism `f : Hs →* Circle` is `toCircle` of a model character. -/
theorem exists_model_char_of_hom (hL : IsListOf E H Hs) (f : Hs →* Circle) :
    ∃ χ ∈ E.tab.chars E.tab.exponent H, toCircle E E.tab.exponent H χ = extHom Hs f :=
  toCircle_surjective hL (extHom_isChr f)

/-- The homomorphism `Hs →* Circle` of a model character. -/
noncomputable def charHom (hL : IsListOf E H Hs) {χ : Chr} (hχ : χ ∈ E.tab.chars E.tab.exponent H) :
    Hs →* Circle :=
  (toCircle_isChr_of_mem_chars hL hχ).hom

theorem toCircle_eq_extHom (hL : IsListOf E H Hs) {χ : Chr}
    (hχ : χ ∈ E.tab.chars E.tab.exponent H) :
    toCircle E E.tab.exponent H χ = extHom Hs (charHom hL hχ) := by
  funext g
  by_cases hg : g ∈ Hs
  · simp [extHom, hg, charHom]
  · simp [extHom, hg, (toCircle_isChr_of_mem_chars hL hχ).1 g hg]

/-- **Counting (REVIEW).**  The model's characters are in bijection with `Hom(Hs, Circle)`:
`(T.chars D H).toFinset` has exactly `Nat.card (Hs →* Circle)` elements.  (Holds for every subgroup, no
commutativity needed; duplicates in the *list* `T.chars D H` would not matter here.) -/
theorem card_chars_eq_natCard (hL : IsListOf E H Hs) :
    (E.tab.chars E.tab.exponent H).toFinset.card = Nat.card (Hs →* Circle) := by
  classical
  have hD : 0 < E.tab.exponent := exponent_pos _
  let Φ : {χ // χ ∈ (E.tab.chars E.tab.exponent H).toFinset} → (Hs →* Circle) :=
    fun χ => charHom hL (List.mem_toFinset.mp χ.2)
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro χ χ' h
      apply Subtype.ext
      refine toCircle_injective hL hD (isHom_of_mem_chars _ _ _ (List.mem_toFinset.mp χ.2))
        (isHom_of_mem_chars _ _ _ (List.mem_toFinset.mp χ'.2)) ?_
      rw [toCircle_eq_extHom hL (List.mem_toFinset.mp χ.2), toCircle_eq_extHom hL (List.mem_toFinset.mp χ'.2)]
      exact congrArg (fun f : Hs →* Circle => extHom Hs f) h
    · intro f
      obtain ⟨χ, hχ, hχf⟩ := exists_model_char_of_hom hL f
      refine ⟨⟨χ, List.mem_toFinset.mpr hχ⟩, ?_⟩
      apply DFunLike.ext
      intro x
      have := congrFun hχf x
      simp only [Φ, charHom, IsChr.hom_apply, this, extHom, x.2, ↓reduceDIte]
      
  rw [← Nat.card_eq_of_bijective Φ hΦ, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem natCard_eq_length (hL : IsListOf E H Hs) : Nat.card Hs = H.length := by
  have e : Hs ≃ {i // i ∈ H} :=
    { toFun := fun g => ⟨idx E g, (hL.mem_iff g).mp g.2⟩
      invFun := fun i => ⟨E.els[i.1]'(hL.lt i.1 i.2),
        (hL.mem_iff _).mpr (by rw [idx_els E _ (hL.lt _ i.2)]; exact i.2)⟩
      left_inv := fun g => Subtype.ext (els_idx E g)
      right_inv := fun i => Subtype.ext (idx_els E i.1 (hL.lt i.1 i.2)) }
  rw [Nat.card_congr e, Nat.card_congr (Equiv.subtypeEquivRight (q := fun i => i ∈ H.toFinset)
    (fun i => by simp)), Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hL.nodup]

theorem comm_of_isAbelian (hL : IsListOf E H Hs) (hab : E.tab.isAbelian H = true) :
    ∀ x ∈ Hs, ∀ y ∈ Hs, x * y = y * x := by
  intro x hx y hy
  have hx' := (hL.mem_iff x).mp hx
  have hy' := (hL.mem_iff y).mp hy
  simp only [GTab.isAbelian, List.all_eq_true, beq_iff_eq] at hab
  have := hab _ hx' _ hy'
  rw [idx_mul, idx_mul] at this
  exact idx_inj E this

/-- **Counting, abelian case (REVIEW).**  For an abelian subgroup the model has exactly `|H|` distinct
characters: `(T.chars D H).toFinset.card = |H|`.  General (no concrete group): it combines the bijection
`card_chars_eq_natCard` with B1's `|Hom(H, Circle)| = |H|` (Pontryagin duality). -/
theorem card_chars_eq_length (hL : IsListOf E H Hs) (hab : E.tab.isAbelian H = true) :
    (E.tab.chars E.tab.exponent H).toFinset.card = H.length := by
  have hfin : Finite G :=
    Finite.of_injective (fun g => (⟨idx E g, idx_lt E g⟩ : Fin E.els.length))
      (fun a b h => idx_inj E (Fin.mk.inj h))
  let _ : CommGroup Hs := { (inferInstance : Group Hs) with
    mul_comm := fun a b => Subtype.ext (comm_of_isAbelian hL hab a a.2 b b.2) }
  rw [card_chars_eq_natCard hL, SNFCert.Roadmap.Pontryagin.natCard_hom_circle (H := Hs),
    natCard_eq_length hL]

end Hom

/-! ## 7. Connection with `T.subgroups` and the summary theorem -/

section Summary

theorem subgroups_isSubList (T : GTab) (hT : T.IsGroupTab) : ∀ H ∈ T.subgroups, IsSubList T H := by
  intro H hH
  obtain ⟨hnd, hlt, hcl⟩ := subgroups_spec T hT H hH
  unfold GTab.subgroups at hH
  dsimp only at hH
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hH
  have hgood := subgroups_go_good T T.cyclicReps (cyclicReps_lt T) T.size [([], [T.one])]
    (by intro q hq; simp at hq; subst hq; exact ⟨by simp, Or.inl rfl⟩) p hp
  obtain ⟨hg, h | h⟩ := hgood
  · refine ⟨hnd, hlt, hcl, ?_⟩
    rw [h]; simp
  · refine ⟨hnd, hlt, hcl, ?_⟩
    rw [h]; exact (closure_spec T hT p.1 hg).2.1

variable {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G)

/-- Every subgroup listed by `T.subgroups` is the list of a Lean subgroup of `G`. -/
theorem exists_subgroup_of_mem_subgroups {H : List ℕ} (hH : H ∈ E.tab.subgroups) :
    ∃ Hs : Subgroup G, IsListOf E H Hs :=
  exists_subgroup_of_isSubList (subgroups_isSubList E.tab E.isGroupTab H hH)

/-- **Summary of the character bridge (REVIEW).**  For every subgroup `H ∈ T.subgroups` of the table of a finite
group `G` (enumerated by `E`) there is a Lean subgroup `Hs ≤ G` such that, with `D = T.exponent`:
1. (soundness) every `χ ∈ T.chars D H` gives, via `toCircle`, a character of `Hs` (`IsChr`);
2. (injectivity) distinct `χ ≠ χ'` in `T.chars D H` give distinct functions;
3. (completeness) every character `b` of `Hs` (`IsChr Hs b`) is `toCircle χ` for some `χ ∈ T.chars D H`.
So `toCircle` is a bijection from the model's `H^∨` onto the characters of `Hs`.  Not covered: that *every*
subgroup of `G` appears in `T.subgroups` (task B4). -/
theorem chars_bridge {H : List ℕ} (hH : H ∈ E.tab.subgroups) :
    ∃ Hs : Subgroup G, IsListOf E H Hs ∧
      (∀ χ ∈ E.tab.chars E.tab.exponent H, IsChr Hs (toCircle E E.tab.exponent H χ)) ∧
      (∀ χ ∈ E.tab.chars E.tab.exponent H, ∀ χ' ∈ E.tab.chars E.tab.exponent H,
        toCircle E E.tab.exponent H χ = toCircle E E.tab.exponent H χ' → χ = χ') ∧
      (∀ b, IsChr Hs b → ∃ χ ∈ E.tab.chars E.tab.exponent H, toCircle E E.tab.exponent H χ = b) := by
  obtain ⟨Hs, hL⟩ := exists_subgroup_of_mem_subgroups E hH
  exact ⟨Hs, hL, fun χ hχ => toCircle_isChr_of_mem_chars hL hχ,
    fun χ hχ χ' hχ' h => toCircle_injective hL (exponent_pos _) (isHom_of_mem_chars _ _ _ hχ)
      (isHom_of_mem_chars _ _ _ hχ') h,
    fun b hb => toCircle_surjective hL hb⟩

end Summary

/-! ## 8. Concrete kernel-checked instances: `C₃` and `S₃` -/

section Concrete

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {H : List ℕ} {Hs : Subgroup G}

/-- If the list `T.chars D H` has no repetition (a kernel-checkable property), its length is the number of
homomorphisms `Hs →* Circle`. -/
theorem length_chars_eq_natCard (hL : IsListOf E H Hs)
    (hnd : (E.tab.chars E.tab.exponent H).Nodup) :
    (E.tab.chars E.tab.exponent H).length = Nat.card (Hs →* Circle) := by
  rw [← card_chars_eq_natCard hL, List.toFinset_card_of_nodup hnd]

end Concrete

/-- Kernel-checkable: for every *abelian* subgroup `H` of the table, `T.chars` has no repetition and exactly
`|H|` entries. -/
def charsCountNodupOK (T : GTab) : Bool :=
  (T.subgroups.filter T.isAbelian).all fun H =>
    decide ((T.chars T.exponent H).Nodup) && (T.chars T.exponent H).length == H.length

theorem charsCountNodupOK_spec {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G)
    (h : charsCountNodupOK E.tab = true) {H : List ℕ} (hH : H ∈ E.tab.subgroups)
    (hab : E.tab.isAbelian H = true) :
    (E.tab.chars E.tab.exponent H).Nodup ∧ (E.tab.chars E.tab.exponent H).length = H.length := by
  unfold charsCountNodupOK at h
  rw [List.all_eq_true] at h
  have := h H (List.mem_filter.mpr ⟨hH, hab⟩)
  simpa [Bool.and_eq_true] using this

/-- **Sanity check for any group whose table passes `charsCountNodupOK`** (a `decide +kernel` fact): for each
abelian `H ∈ T.subgroups` there is a Lean subgroup `Hs` with `|T.chars D H| = |H| = Nat.card (Hs →* Circle)`
(the last equality is B1's Pontryagin count, proved in general). -/
theorem chars_count_of_check {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G)
    (h : charsCountNodupOK E.tab = true) {H : List ℕ} (hH : H ∈ E.tab.subgroups)
    (hab : E.tab.isAbelian H = true) :
    ∃ Hs : Subgroup G, IsListOf E H Hs ∧
      (E.tab.chars E.tab.exponent H).length = Nat.card (Hs →* Circle) ∧
      Nat.card (Hs →* Circle) = H.length := by
  obtain ⟨Hs, hL⟩ := exists_subgroup_of_mem_subgroups E hH
  obtain ⟨hnd, hlen⟩ := charsCountNodupOK_spec E h hH hab
  refine ⟨Hs, hL, length_chars_eq_natCard hL hnd, ?_⟩
  rw [← length_chars_eq_natCard hL hnd, hlen]

theorem c3_charsCountNodup : charsCountNodupOK c3E.tab = true := by decide +kernel
theorem s3_charsCountNodup : charsCountNodupOK s3E.tab = true := by decide +kernel

/-- (Redundant with `charsCountNodupOK`, but shows the actual numbers.)  The abelian subgroups of `S₃`
(trivial, three of order 2, one of order 3) and the numbers of their model characters. -/
theorem s3_chars_sizes :
    (s3E.tab.subgroups.filter s3E.tab.isAbelian).map
        (fun H => (H.length, (s3E.tab.chars s3E.tab.exponent H).length))
      = [(1, 1), (2, 2), (2, 2), (3, 3), (2, 2)] := by decide +kernel

theorem c3_chars_sizes :
    (c3E.tab.subgroups.filter c3E.tab.isAbelian).map
        (fun H => (H.length, (c3E.tab.chars c3E.tab.exponent H).length))
      = [(1, 1), (3, 3)] := by decide +kernel

/-- `S₃`, end to end: every abelian subgroup of `S₃` in the model has a Lean subgroup `Hs` with
`#model characters = |H| = Nat.card (Hs →* Circle)`. -/
theorem s3_chars_count {H : List ℕ} (hH : H ∈ s3E.tab.subgroups) (hab : s3E.tab.isAbelian H = true) :
    ∃ Hs : Subgroup (Equiv.Perm (Fin 3)), IsListOf s3E H Hs ∧
      (s3E.tab.chars s3E.tab.exponent H).length = Nat.card (Hs →* Circle) ∧
      Nat.card (Hs →* Circle) = H.length :=
  chars_count_of_check s3E s3_charsCountNodup hH hab

theorem c3_chars_count {H : List ℕ} (hH : H ∈ c3E.tab.subgroups) (hab : c3E.tab.isAbelian H = true) :
    ∃ Hs : Subgroup (Multiplicative (ZMod 3)), IsListOf c3E H Hs ∧
      (c3E.tab.chars c3E.tab.exponent H).length = Nat.card (Hs →* Circle) ∧
      Nat.card (Hs →* Circle) = H.length :=
  chars_count_of_check c3E c3_charsCountNodup hH hab

end SNFCert.Roadmap.CharBridge

#print axioms SNFCert.Roadmap.CharBridge.map_mem_chars
#print axioms SNFCert.Roadmap.CharBridge.toCircle_isChr
#print axioms SNFCert.Roadmap.CharBridge.toCircle_injective
#print axioms SNFCert.Roadmap.CharBridge.toCircle_surjective
#print axioms SNFCert.Roadmap.CharBridge.chars_bridge
#print axioms SNFCert.Roadmap.CharBridge.card_chars_eq_length
#print axioms SNFCert.Roadmap.CharBridge.s3_chars_count
#print axioms SNFCert.Roadmap.CharBridge.c3_chars_count
