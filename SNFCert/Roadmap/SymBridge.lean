import Mathlib
import SNFCert.Roadmap.SubgroupBridge
import SNFCert.Roadmap.Pontryagin

/-!
# B6a — the symbols of the model are the symbols of the paper (R7), for an arbitrary enumerated group

Part 1 of this file (order facts): `lexLt` as a total order on characters, sortedness of `sortBy lexLt`,
`dedupAdj`, `T.chars` and the characterisation of `msets`.
-/

namespace SNFCert.Roadmap.SymBridge

open SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SubgroupBridge
open SNFCert.Roadmap.Thm52 (IsChr)

/-! ## 1. `lexLt` on characters: sorting, deduplication, `msets` -/

/-- `a ≤ b` for lists of naturals in the lexicographic order of `lexLt`. -/
def LeC (a b : List ℕ) : Prop := lexLt b a = false

/-- `a < b`. -/
def LtC (a b : List ℕ) : Prop := lexLt a b = true

theorem LeC.refl (a : List ℕ) : LeC a a := lexLt_irrefl a

theorem LeC.trans {a b c : List ℕ} (h1 : LeC a b) (h2 : LeC b c) : LeC a c := by
  unfold LeC at *
  by_contra hc
  have hc' : lexLt c a = true := by simpa using hc
  by_cases hab : lexLt a b = true
  · have := lexLt_trans _ _ _ hc' hab
    rw [h2] at this; exact absurd this (by simp)
  · have hab' : lexLt a b = false := by simpa using hab
    have := lexLt_tricho _ _ hab' h1
    subst this
    rw [h2] at hc'; exact absurd hc' (by simp)

theorem LeC.antisymm {a b : List ℕ} (h1 : LeC a b) (h2 : LeC b a) : a = b :=
  lexLt_tricho _ _ h2 h1

theorem LeC.total (a b : List ℕ) : LeC a b ∨ LeC b a := by
  unfold LeC
  by_cases h : lexLt b a = true
  · right; exact lexLt_asymm _ _ h
  · left; simpa using h

theorem LtC.not_le {a b : List ℕ} (h : LtC a b) : ¬ LeC b a := by
  unfold LtC at h; unfold LeC; simp [h]

theorem not_le_lt {a b : List ℕ} (h : ¬ LeC b a) : LtC a b := by
  unfold LeC at h; unfold LtC; simpa using h

theorem LtC.le {a b : List ℕ} (h : LtC a b) : LeC a b := lexLt_asymm _ _ h

theorem LtC.trans {a b c : List ℕ} (h1 : LtC a b) (h2 : LtC b c) : LtC a c := lexLt_trans _ _ _ h1 h2

/-- `insertBy` keeps a list sorted. -/
theorem pairwise_insertBy_le (x : List ℕ) :
    ∀ l : List (List ℕ), l.Pairwise LeC → (insertBy lexLt x l).Pairwise LeC
  | [] => by intro _; simp [insertBy]
  | y :: ys => by
    intro h
    rw [List.pairwise_cons] at h
    unfold insertBy
    by_cases hxy : lexLt x y = true
    · simp only [hxy, ite_true]
      rw [List.pairwise_cons, List.pairwise_cons]
      have hxy' : LeC x y := lexLt_asymm _ _ hxy
      refine ⟨?_, ?_, h.2⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy'
        · exact hxy'.trans (h.1 z hz)
      · exact h.1
    · simp only [hxy, Bool.false_eq_true, ite_false]
      rw [List.pairwise_cons]
      refine ⟨?_, pairwise_insertBy_le x ys h.2⟩
      intro z hz
      rcases (mem_insertBy _ _ _ _).mp hz with rfl | hz
      · unfold LeC; simpa using hxy
      · exact h.1 z hz

theorem sortBy_sorted : ∀ l : List (List ℕ), (sortBy lexLt l).Pairwise LeC
  | [] => by simp [sortBy]
  | y :: t => by
    unfold sortBy at *
    simp only [List.foldr_cons]
    exact pairwise_insertBy_le y _ (sortBy_sorted t)

theorem insertBy_perm {α : Type} (lt : α → α → Bool) (x : α) :
    ∀ l : List α, (insertBy lt x l).Perm (x :: l)
  | [] => by simp [insertBy]
  | y :: ys => by
    unfold insertBy
    split_ifs
    · exact List.Perm.refl _
    · exact ((insertBy_perm lt x ys).cons y).trans (List.Perm.swap x y ys)

theorem sortBy_perm {α : Type} (lt : α → α → Bool) : ∀ l : List α, (sortBy lt l).Perm l
  | [] => by simp [sortBy]
  | y :: t => by
    unfold sortBy at *
    simp only [List.foldr_cons]
    exact (insertBy_perm lt y _).trans ((sortBy_perm lt t).cons y)

/-- `dedupAdj` of a sorted list is strictly sorted. -/
theorem pairwise_dedupAdj : ∀ l : List (List ℕ), l.Pairwise LeC → (dedupAdj l).Pairwise LtC
  | [] => by intro _; simp [dedupAdj]
  | a :: l => by
    intro h
    cases l with
    | nil => simp [dedupAdj]
    | cons b t =>
      rw [List.pairwise_cons] at h
      have ih := pairwise_dedupAdj (b :: t) h.2
      unfold dedupAdj
      by_cases hab : (a == b) = true
      · simp only [hab, ite_true]; exact ih
      · simp only [hab, Bool.false_eq_true, ite_false]
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, ih⟩
        have hz' := mem_of_mem_dedupAdj _ _ hz
        have haz : LeC a z := h.1 z hz'
        by_contra hnl
        have hza : LeC z a := by unfold LtC at hnl; unfold LeC; simpa using hnl
        have hzeq : a = z := haz.antisymm hza
        have hbz : LeC b z := by
          rcases List.mem_cons.mp hz' with hzb | hzt
          · rw [hzb]; exact LeC.refl _
          · exact (List.pairwise_cons.mp h.2).1 z hzt
        rw [← hzeq] at hbz
        exact hab (by simpa using (h.1 b List.mem_cons_self).antisymm hbz)

theorem chars_sorted (T : GTab) (D : ℕ) (H : List ℕ) : (T.chars D H).Pairwise LtC := by
  unfold GTab.chars
  dsimp only
  exact pairwise_dedupAdj _ (sortBy_sorted _)

/-! ### `msets` -/

theorem msets_zero {α : Type} (L : List α) : msets L 0 = [[]] := rfl

theorem msets_nil_succ {α : Type} (r : ℕ) : msets ([] : List α) (r + 1) = [] := by
  simp [msets]

theorem msets_cons_succ {α : Type} (a : α) (L : List α) (r : ℕ) :
    msets (a :: L) (r + 1) = (msets (a :: L) r).map (a :: ·) ++ msets L (r + 1) := by
  conv_lhs => unfold msets
  simp only [List.tails_cons, List.flatMap_cons]
  rfl

/-- **Characterisation of `msets`.**  For a strictly sorted `L`, `msets L r` consists exactly of the non-decreasing
lists of length `r` all of whose entries are in `L`. -/
theorem mem_msets_iff (r : ℕ) : ∀ (L : List (List ℕ)), L.Pairwise LtC → ∀ β : List (List ℕ),
    β ∈ msets L r ↔ β.length = r ∧ (∀ b ∈ β, b ∈ L) ∧ β.Pairwise LeC := by
  induction r with
  | zero =>
    intro L _ β
    simp only [msets_zero, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | succ r ihr =>
    intro L
    induction L with
    | nil =>
      intro _ β
      rw [msets_nil_succ]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨hl, hb, -⟩
      cases β with
      | nil => simp at hl
      | cons x t => exact absurd (hb x List.mem_cons_self) (by simp)
    | cons a L ihL =>
      intro hL β
      rw [List.pairwise_cons] at hL
      rw [msets_cons_succ, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨β', hβ', rfl⟩ | h)
        · obtain ⟨h1, h2, h3⟩ := (ihr (a :: L) (List.pairwise_cons.mpr hL) β').mp hβ'
          refine ⟨by simp [h1], ?_, ?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact List.mem_cons_self
            · exact h2 b hb
          · rw [List.pairwise_cons]
            refine ⟨fun b hb => ?_, h3⟩
            rcases List.mem_cons.mp (h2 b hb) with rfl | hbL
            · exact LeC.refl _
            · exact (hL.1 b hbL).le
        · obtain ⟨h1, h2, h3⟩ := (ihL hL.2 β).mp h
          exact ⟨h1, fun b hb => List.mem_cons_of_mem _ (h2 b hb), h3⟩
      · rintro ⟨h1, h2, h3⟩
        cases β with
        | nil => simp at h1
        | cons x β' =>
          rw [List.pairwise_cons] at h3
          by_cases hxa : x = a
          · subst hxa
            left
            refine ⟨β', (ihr (x :: L) (List.pairwise_cons.mpr hL) β').mpr ⟨by simpa using h1, ?_, h3.2⟩, rfl⟩
            intro b hb; exact h2 b (List.mem_cons_of_mem _ hb)
          · right
            have hxL : x ∈ L := by
              rcases List.mem_cons.mp (h2 x List.mem_cons_self) with h | h
              · exact absurd h hxa
              · exact h
            have hall : ∀ b ∈ x :: β', b ∈ L := by
              intro b hb
              rcases List.mem_cons.mp (h2 b hb) with h | h
              · -- `b = a`, but `x ≤ b = a` and `a < x`
                exfalso
                have hxb : LeC x b := by
                  rcases List.mem_cons.mp hb with rfl | hb'
                  · exact LeC.refl _
                  · exact h3.1 b hb'
                rw [h] at hxb
                exact (hL.1 x hxL).not_le hxb
              · exact h
            exact (ihL hL.2 _).mpr ⟨h1, hall, List.pairwise_cons.mpr h3⟩

/-! ## 2. Algebra of the model characters transported through `toCircle` -/

section CharFacts

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {H : List ℕ} {Hs : Subgroup G}

/-- `T.exponent`-valued `toCircle` (the only `D` the model uses). -/
noncomputable abbrev tc (E : GroupEnum G) (H : List ℕ) : Chr → G → Circle :=
  toCircle E E.tab.exponent H

theorem val_czero (H : List ℕ) (x : ℕ) : Chr.val H (czero H) x = 0 := by
  simp [Chr.val, czero, List.getD_eq_getElem?_getD]

theorem isHom_czero (T : GTab) {D : ℕ} (hD : 0 < D) (H : List ℕ) : T.isHom D H (czero H) = true := by
  rw [isHom_iff]
  refine ⟨by simp [czero], fun x hx => ?_, fun a _ b _ => by simp [val_czero]⟩
  simp only [czero, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact hD

theorem toCircle_czero (E : GroupEnum G) (D : ℕ) (H : List ℕ) : toCircle E D H (czero H) = 1 := by
  funext g
  simp [toCircle, val_czero]

theorem val_cadd {D : ℕ} {a b : Chr} (hl : a.length = b.length) (H : List ℕ) (x : ℕ) :
    Chr.val H (cadd D a b) x = (Chr.val H a x + Chr.val H b x) % D := by
  unfold Chr.val
  by_cases hp : posOf x H < a.length
  · have hp' : posOf x H < b.length := hl ▸ hp
    have hp'' : posOf x H < (cadd D a b).length := by rw [length_cadd]; omega
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp', List.getD_eq_getElem _ _ hp'']
    simp [cadd]
  · have h2 : b.length ≤ posOf x H := by omega
    have h3 : (cadd D a b).length ≤ posOf x H := by rw [length_cadd]; omega
    rw [getD_zero_of_ge a (by omega), getD_zero_of_ge b h2, getD_zero_of_ge _ h3]
    simp

theorem mod_add_mod_aux (D p q r s : ℕ) : ((p + q) % D + (r + s) % D) % D = ((p + r) % D + (q + s) % D) % D := by
  rw [← Nat.add_mod, ← Nat.add_mod]; congr 1; omega

theorem isHom_cadd {T : GTab} {D : ℕ} (hD : 0 < D) {H : List ℕ} {a b : Chr}
    (ha : T.isHom D H a = true) (hb : T.isHom D H b = true) : T.isHom D H (cadd D a b) = true := by
  obtain ⟨hla, -, hha⟩ := (isHom_iff _ _ _ _).mp ha
  obtain ⟨hlb, -, hhb⟩ := (isHom_iff _ _ _ _).mp hb
  have hl : a.length = b.length := hla.trans hlb.symm
  rw [isHom_iff]
  refine ⟨by rw [length_cadd, hla, hlb]; simp, lt_cadd D hD a b, fun x hx y hy => ?_⟩
  rw [val_cadd hl, val_cadd hl, val_cadd hl, hha x hx y hy, hhb x hx y hy]
  exact mod_add_mod_aux D _ _ _ _

/-- **`toCircle` turns the pointwise sum of two model characters into the product** (the group law of `H^∨`
written additively in the model). -/
theorem toCircle_cadd {D : ℕ} (hD : 0 < D) {a b : Chr} (hl : a.length = b.length) (E : GroupEnum G) (H : List ℕ) :
    toCircle E D H (cadd D a b) = toCircle E D H a * toCircle E D H b := by
  funext g
  by_cases h : idx E g ∈ H
  · simp only [toCircle, h, ↓reduceIte, Pi.mul_apply, val_cadd hl, zeta_pow_mod hD, pow_add]
  · simp [toCircle, h]

/-- A model character in `isHom` form belongs to `T.chars`. -/
theorem mem_chars_of_isHom (hL : IsListOf E H Hs) {χ : Chr} (hχ : E.tab.isHom E.tab.exponent H χ = true) :
    χ ∈ E.tab.chars E.tab.exponent H := by
  obtain ⟨χ', hχ', he⟩ := toCircle_surjective hL (toCircle_isChr hL (exponent_pos _) hχ)
  have := toCircle_injective hL (exponent_pos _) (isHom_of_mem_chars _ _ _ hχ') hχ he
  rwa [this] at hχ'

/-- The left inverse of `toCircle` on the model characters (choice). -/
noncomputable def chrOf (E : GroupEnum G) (H : List ℕ) (b : G → Circle) : Chr :=
  open Classical in
  if h : ∃ χ ∈ E.tab.chars E.tab.exponent H, tc E H χ = b then h.choose else []

theorem chrOf_spec (hL : IsListOf E H Hs) {b : G → Circle} (hb : IsChr Hs b) :
    chrOf E H b ∈ E.tab.chars E.tab.exponent H ∧ tc E H (chrOf E H b) = b := by
  have h := toCircle_surjective hL hb
  unfold chrOf
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

theorem chrOf_tc (hL : IsListOf E H Hs) {χ : Chr} (hχ : χ ∈ E.tab.chars E.tab.exponent H) :
    chrOf E H (tc E H χ) = χ := by
  have hb := toCircle_isChr_of_mem_chars hL hχ
  obtain ⟨h1, h2⟩ := chrOf_spec hL hb
  exact toCircle_injective hL (exponent_pos _) (isHom_of_mem_chars _ _ _ h1) (isHom_of_mem_chars _ _ _ hχ) h2

theorem nodup_of_pairwise_ltc {l : List (List ℕ)} (h : l.Pairwise LtC) : l.Nodup :=
  h.imp (fun {a b} hab e => by subst e; unfold LtC at hab; rw [lexLt_irrefl] at hab; exact absurd hab (by simp))

end CharFacts

/-! ## 3. `charSpan` with several generators, and the generation condition -/

section Span

/-- Predicates preserved by `charSpan.go`. -/
theorem go_pred (D : ℕ) (gs : List Chr) (P : Chr → Prop) (hP : ∀ c, P c → ∀ g ∈ gs, P (cadd D c g)) :
    ∀ (f : ℕ) (S : List Chr), (∀ c ∈ S, P c) → ∀ c ∈ charSpan.go D gs f S, P c := by
  intro f
  induction f with
  | zero => intro S hS c hc; exact hS c hc
  | succ f ih =>
    intro S hS c hc
    simp only [charSpan.go] at hc
    split_ifs at hc with h
    · exact hS c hc
    · refine ih _ (fun d hd => ?_) c hc
      rw [mem_uniq] at hd
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hd
      rcases hd with hd | ⟨s, hs, g, hg, rfl⟩
      · exact hS d hd
      · exact hP s (hS s hs) g hg

theorem go_sub (D : ℕ) (gs : List Chr) :
    ∀ (f : ℕ) (S : List Chr), ∀ c ∈ S, c ∈ charSpan.go D gs f S := by
  intro f
  induction f with
  | zero => intro S c hc; exact hc
  | succ f ih =>
    intro S c hc
    simp only [charSpan.go]
    split_ifs with h
    · exact hc
    · exact ih _ c ((mem_uniq _ _).mpr (List.mem_append_left _ hc))

/-- **Fixpoint of `charSpan`.**  `Q` = "is a homomorphism" (any predicate closed under adding a generator);
if the set of `Q`-lists has at most `N` members (`hbound`) and a duplicate-free list of `N` of them contains all
(`hfull`), then `charSpan.go D gs f S` with `N ≤ |S| + f` is closed under adding the generators. -/
theorem go_closed (D : ℕ) (gs : List Chr) (Q : Chr → Prop) (N : ℕ)
    (hQ : ∀ c, Q c → ∀ g ∈ gs, Q (cadd D c g))
    (hbound : ∀ S : List Chr, S.Nodup → (∀ c ∈ S, Q c) → S.length ≤ N)
    (hfull : ∀ S : List Chr, S.Nodup → (∀ c ∈ S, Q c) → S.length = N → ∀ c, Q c → c ∈ S) :
    ∀ (f : ℕ) (S : List Chr), S.Nodup → (∀ c ∈ S, Q c) → N ≤ S.length + f →
      ∀ c ∈ charSpan.go D gs f S, ∀ g ∈ gs, cadd D c g ∈ charSpan.go D gs f S := by
  intro f
  induction f with
  | zero =>
    intro S hnd hS hN c hc g hg
    simp only [charSpan.go] at hc ⊢
    have := hfull S hnd hS (le_antisymm (hbound S hnd hS) (by omega))
    exact this _ (hQ c (hS c hc) g hg)
  | succ f ih =>
    intro S hnd hS hN c hc g hg
    have key : ∀ c ∈ S, ∀ g ∈ gs, cadd D c g ∈ uniq (S ++ S.flatMap fun s => gs.map fun g => cadd D s g) := by
      intro c hc g hg
      rw [mem_uniq]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨g, hg, rfl⟩⟩)
    have hsub : ∀ c ∈ S, c ∈ uniq (S ++ S.flatMap fun s => gs.map fun g => cadd D s g) :=
      fun c hc => (mem_uniq _ _).mpr (List.mem_append_left _ hc)
    have hS'Q : ∀ c ∈ uniq (S ++ S.flatMap fun s => gs.map fun g => cadd D s g), Q c := by
      intro d hd
      rw [mem_uniq] at hd
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hd
      rcases hd with hd | ⟨s, hs, g, hg, rfl⟩
      · exact hS d hd
      · exact hQ s (hS s hs) g hg
    have hS'nd := nodup_uniq (S ++ S.flatMap fun s => gs.map fun g => cadd D s g)
    by_cases hlen : (uniq (S ++ S.flatMap fun s => gs.map fun g => cadd D s g)).length == S.length
    · have hlen' : (uniq (S ++ S.flatMap fun s => gs.map fun g => cadd D s g)).length = S.length := by simpa using hlen
      have hfix := subset_of_nodup_length hnd hsub (le_of_eq hlen')
      simp only [charSpan.go, hlen, ite_true] at hc ⊢
      exact hfix _ (key c hc g hg)
    · have hlt : S.length < (uniq (S ++ S.flatMap fun s => gs.map fun g => cadd D s g)).length := by
        have hle : S.length ≤ (uniq (S ++ S.flatMap fun s => gs.map fun g => cadd D s g)).length := by
          have := List.Nodup.length_le_of_subset hnd hsub
          exact this
        have hne : (uniq (S ++ S.flatMap fun s => gs.map fun g => cadd D s g)).length ≠ S.length := by
          intro h; apply hlen; simpa using h
        omega
      simp only [charSpan.go, hlen, Bool.false_eq_true, ite_false] at hc ⊢
      exact ih _ hS'nd hS'Q (by omega) c hc g hg

end Span

end SNFCert.Roadmap.SymBridge
