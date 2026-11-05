import Mathlib
import SNFCert.Roadmap.SubgroupBridge
import SNFCert.Roadmap.Pontryagin

/-!
# B6a — the symbols of the model are the symbols of the paper (R7), for an arbitrary enumerated group (part 1)

Goal of B6a (see `SymBridge2.lean` for the main theorem `symbolsEquiv`): for every `E : GroupEnum G` and `n`, the list
`E.tab.symbols n` of the executable model (`SNFCert/BC/Model.lean`) is in bijection with R7's abstract symbols
`Thm52.Sym G n` (`SNFCert/Roadmap/Thm52Sym.lean`).  This file holds the ingredients; everything is PROVED, `#print axioms`
at the end lists only `propext`, `Classical.choice`, `Quot.sound`.

1. **Order facts** (`LeC`, `LtC`, `sortBy_sorted`, `sortBy_perm`, `pairwise_dedupAdj`, `chars_sorted`): `lexLt` is a total
   order on characters, `T.chars` is strictly sorted, so a *multiset* of characters has exactly one sorted list.
   `mem_msets_iff`: for strictly sorted `L`, `msets L r` = the non-decreasing lists of length `r` with entries in `L`.
2. **Algebra of `toCircle`** (`toCircle_cadd`, `isHom_cadd`, `isHom_czero`, `mem_chars_of_isHom`, `chrOf`): the model's
   `cadd` is the pointwise product of Circle-valued characters; `chrOf` is a left inverse of `toCircle` on `T.chars`.
3. **The generation condition** (`go_closed`, `generates_iff`): the model's `GTab.generates` (every character lies in
   `charSpan D H β`) is equivalent to R7's `Sym.gen` (trivial common kernel).  Uses the fixpoint analysis of the `charSpan`
   iteration (it stabilises within `|H|` rounds because `|H^∨| = |H|`, B3 + B1) and Pontryagin duality (B1).
4. **Unfolding membership** (`mem_symbols_iff`): `s ∈ T.symbols n` iff `H ∈ subgroups`, `H ≠ [1]`, `H` abelian,
   `Y ∈ ysOf H`, `β ∈ msets nz (r+1)` for some `r < n`, `generates`.
-/

namespace SNFCert.Roadmap.SymBridge

open SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SubgroupBridge
open SNFCert.Roadmap.Thm52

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

section Gen

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {H : List ℕ} {Hs : Subgroup G}

theorem finite_of_enum (E : GroupEnum G) : Finite G :=
  Finite.of_injective (fun g => (⟨idx E g, idx_lt E g⟩ : Fin E.els.length))
    (fun a b h => idx_inj E (Fin.mk.inj h))

/-- Converse of `comm_of_isAbelian`. -/
theorem isAbelian_of_comm (hL : IsListOf E H Hs) (hcomm : ∀ x ∈ Hs, ∀ y ∈ Hs, x * y = y * x) :
    E.tab.isAbelian H = true := by
  simp only [GTab.isAbelian, List.all_eq_true, beq_iff_eq]
  intro a ha b hb
  have hal := hL.lt a ha
  have hbl := hL.lt b hb
  have ha' : E.els[a] ∈ Hs := (hL.mem_iff _).mpr (by rw [idx_els E a hal]; exact ha)
  have hb' : E.els[b] ∈ Hs := (hL.mem_iff _).mpr (by rw [idx_els E b hbl]; exact hb)
  have h := congrArg (idx E) (hcomm _ ha' _ hb')
  rw [← idx_mul, ← idx_mul, idx_els E a hal, idx_els E b hbl] at h
  exact h

theorem inv_mul_of_mul {M : Type*} [Group M] [Finite M] (P : M → Prop) (x : M) (hx : ∀ y, P y → P (x * y)) :
    ∀ y, P y → P (x⁻¹ * y) := by
  have hk : ∀ k : ℕ, ∀ y, P y → P (x ^ k * y) := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', mul_assoc]; exact hx _ (ih y hy)
  intro y hy
  have hm : 0 < orderOf x := orderOf_pos x
  have : x⁻¹ = x ^ (orderOf x - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hm, pow_orderOf_eq_one]
  rw [this]
  exact hk _ y hy

/-- The length of `T.chars D H` for an abelian subgroup: `|H|`. -/
theorem chars_length (hL : IsListOf E H Hs) (hab : E.tab.isAbelian H = true) :
    (E.tab.chars E.tab.exponent H).length = H.length := by
  rw [← card_chars_eq_length hL hab, List.toFinset_card_of_nodup (nodup_of_pairwise_ltc (chars_sorted _ _ _))]

/-- **The generation condition of the model is the generation condition of the paper (R7's `Sym.gen`).**
Let `H` be the index list of an abelian subgroup `Hs`, `β` a list of model characters of `H`.  Then
`GTab.generates D H (T.chars D H) β` (the code: every character of `H` is in `charSpan D H β`) holds iff the common
kernel of the `toCircle` images of `β` in `Hs` is trivial. -/
theorem generates_iff (hL : IsListOf E H Hs) (hab : E.tab.isAbelian H = true)
    {β : List Chr} (hβ : ∀ b ∈ β, E.tab.isHom E.tab.exponent H b = true) :
    GTab.generates E.tab.exponent H (E.tab.chars E.tab.exponent H) β = true ↔
      ∀ x ∈ Hs, (∀ b ∈ β, tc E H b x = 1) → x = 1 := by
  have hD : 0 < E.tab.exponent := exponent_pos E.tab
  have hcomm := comm_of_isAbelian hL hab
  have := finite_of_enum E
  let _ : CommGroup Hs := { (inferInstance : Group Hs) with
    mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2) }
  set D := E.tab.exponent with hDdef
  have hQ : ∀ c, E.tab.isHom D H c = true → ∀ g ∈ β, E.tab.isHom D H (cadd D c g) = true :=
    fun c hc g hg => isHom_cadd hD hc (hβ g hg)
  have hbound : ∀ S : List Chr, S.Nodup → (∀ c ∈ S, E.tab.isHom D H c = true) → S.length ≤ H.length := by
    intro S hS hQS
    have hsub : S.toFinset ⊆ (E.tab.chars D H).toFinset := by
      intro c hc
      exact List.mem_toFinset.mpr (mem_chars_of_isHom hL (hQS c (List.mem_toFinset.mp hc)))
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hS, card_chars_eq_length hL hab] at this
  have hfull : ∀ S : List Chr, S.Nodup → (∀ c ∈ S, E.tab.isHom D H c = true) → S.length = H.length →
      ∀ c, E.tab.isHom D H c = true → c ∈ S := by
    intro S hS hQS hlen c hc
    have := subset_of_nodup_length hS (fun c hc => mem_chars_of_isHom hL (hQS c hc))
      (by rw [chars_length hL hab]; omega) c (mem_chars_of_isHom hL hc)
    exact this
  have hclosed : ∀ c ∈ charSpan D H β, ∀ g ∈ β, cadd D c g ∈ charSpan D H β :=
    go_closed D β _ H.length hQ hbound hfull H.length [czero H] (List.nodup_singleton _)
      (by simpa using isHom_czero E.tab hD H) (by simp)
  have hczero : czero H ∈ charSpan D H β := go_sub D β _ _ _ (by simp)
  have hSh : ∀ c ∈ charSpan D H β, E.tab.isHom D H c = true :=
    go_pred D β _ hQ _ _ (by simpa using isHom_czero E.tab hD H)
  have hlen : ∀ c, E.tab.isHom D H c = true → c.length = H.length := fun c hc =>
    ((isHom_iff _ _ _ _).mp hc).1
  unfold GTab.generates
  simp only [List.all_eq_true, List.contains_iff_mem]
  constructor
  · intro hall x hx hker
    by_contra hx1
    obtain ⟨f, hf⟩ := Pontryagin.exists_hom_circle_ne_one (x := (⟨x, hx⟩ : Hs))
      (fun h => hx1 (congrArg Subtype.val h))
    obtain ⟨χ, hχ, hχf⟩ := exists_model_char_of_hom hL f
    have hP := go_pred D β (fun c => E.tab.isHom D H c = true ∧ tc E H c x = 1)
      (fun c hc g hg => ⟨isHom_cadd hD hc.1 (hβ g hg), by
        have h1 : toCircle E D H c x = 1 := hc.2
        have h2 : toCircle E D H g x = 1 := hker g hg
        show toCircle E D H (cadd D c g) x = 1
        rw [toCircle_cadd hD ((hlen _ hc.1).trans (hlen _ (hβ g hg)).symm), Pi.mul_apply, h1, h2, one_mul]⟩) H.length [czero H]
      (by simpa [toCircle_czero] using isHom_czero E.tab hD H) χ (hall χ hχ)
    have := congrFun hχf x
    simp only [extHom, hx, ↓reduceDIte] at this
    exact hf (this ▸ hP.2)
  · intro hgen c0 hc0
    let S0 : Set (Hs →* Circle) := {f | ∃ b ∈ β, ∀ y : Hs, f y = tc E H b y}
    have hker : ∀ x : Hs, (∀ f ∈ S0, f x = 1) → x = 1 := by
      intro x hx
      refine Subtype.ext (hgen x x.2 fun b hb => ?_)
      have := hx ((toCircle_isChr hL hD (hβ b hb)).hom) ⟨b, hb, fun y => by rw [IsChr.hom_apply]⟩
      rw [IsChr.hom_apply] at this
      exact this
    have htop := (Pontryagin.commonKernel_trivial_iff_closure_eq_top S0).1 hker
    have hf0 : charHom hL hc0 ∈ Subgroup.closure S0 := by rw [htop]; trivial
    have key : ∃ c ∈ charSpan D H β, ∀ y : Hs, charHom hL hc0 y = tc E H c y := by
      have hmul : ∀ x ∈ S0, ∀ y : Hs →* Circle, (∃ c ∈ charSpan D H β, ∀ z : Hs, y z = tc E H c z) →
          ∃ c ∈ charSpan D H β, ∀ z : Hs, (x * y) z = tc E H c z := by
        rintro x ⟨b, hb, hxb⟩ y ⟨c, hcS, hyc⟩
        refine ⟨cadd D c b, hclosed c hcS b hb, fun z => ?_⟩
        show (x * y) z = toCircle E D H (cadd D c b) z
        rw [toCircle_cadd hD ((hlen _ (hSh c hcS)).trans (hlen _ (hβ b hb)).symm), Pi.mul_apply,
          MonoidHom.mul_apply, hxb z, hyc z]
        exact mul_comm _ _
      refine Subgroup.closure_induction_left (p := fun f _ => ∃ c ∈ charSpan D H β, ∀ y : Hs, f y = tc E H c y)
        ?_ ?_ ?_ hf0
      · exact ⟨czero H, hczero, fun y => by simp [toCircle_czero]⟩
      · intro x hx y _ hy
        exact hmul x hx y hy
      · intro x hx y _ hy
        exact inv_mul_of_mul (fun f : Hs →* Circle => ∃ c ∈ charSpan D H β, ∀ z : Hs, f z = tc E H c z) x
          (fun y hy => hmul x hx y hy) y hy
    obtain ⟨c, hcS, hyc⟩ := key
    have e : toCircle E D H c0 = toCircle E D H c := by
      funext g
      by_cases hg : g ∈ Hs
      · have := hyc ⟨g, hg⟩
        simpa [charHom, IsChr.hom_apply] using this
      · rw [(toCircle_isChr_of_mem_chars hL hc0).1 g hg, (toCircle_isChr hL hD (hSh c hcS)).1 g hg]
    have := toCircle_injective hL hD (isHom_of_mem_chars _ _ _ hc0) (hSh c hcS) e
    rw [this]
    exact hcS

end Gen

/-! ## 4. What it means to be a symbol of the model -/

section Mem

theorem mem_ysOf (T : GTab) (H Y : List ℕ) :
    Y ∈ T.ysOf H ↔ Y ∈ T.subgroups ∧ (∀ x ∈ H, x ∈ Y) ∧ ∀ x ∈ Y, x ∈ T.cent H := by
  unfold GTab.ysOf subsetB
  simp [List.mem_filter, List.all_eq_true, List.contains_iff_mem, and_assoc]

/-- **Membership in `T.symbols n`, unfolded.**  `s = (H, Y, β)` is a symbol of the model iff
`H ∈ T.subgroups`, `H ≠ [1]`, `H` abelian, `Y ∈ ysOf H`, and `β` is a multiset (`msets`) of `r+1 ≤ n` nonzero
characters of `H` (`nz`) satisfying `generates`. -/
theorem mem_symbols_iff (T : GTab) (n : ℕ) (s : SNFCert.BC.Sym) :
    s ∈ T.symbols n ↔ s.H ∈ T.subgroups ∧ (s.H != [T.one]) = true ∧ T.isAbelian s.H = true ∧
      s.Y ∈ T.ysOf s.H ∧ ∃ r, r < n ∧
        s.β ∈ msets ((T.chars T.exponent s.H).filter fun c => c != czero s.H) (r + 1) ∧
        GTab.generates T.exponent s.H (T.chars T.exponent s.H) s.β = true := by
  obtain ⟨H, Y, β⟩ := s
  unfold GTab.symbols GTab.symbolsOfH
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨H', ⟨hH', hab', hne'⟩, r, hr, β', ⟨hβ', hg'⟩, Y', hY', he⟩
    obtain ⟨rfl, rfl, rfl⟩ : H' = H ∧ Y' = Y ∧ β' = β := by simpa using he
    exact ⟨hH', hab', hne', hY', r, hr, hβ', hg'⟩
  · rintro ⟨hH, hab, hne, hY, r, hr, hβ, hg⟩
    exact ⟨H, ⟨hH, hab, hne⟩, r, hr, β, ⟨hβ, hg⟩, Y, hY, rfl⟩

end Mem

end SNFCert.Roadmap.SymBridge

#print axioms SNFCert.Roadmap.SymBridge.generates_iff
#print axioms SNFCert.Roadmap.SymBridge.mem_msets_iff
#print axioms SNFCert.Roadmap.SymBridge.mem_symbols_iff
