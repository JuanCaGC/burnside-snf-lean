import Mathlib
import SNFCert.BC.SymbolFacts
import SNFCert.Roadmap.CharBridge

/-!
# B4 — completeness of the subgroup enumeration `T.subgroups`

(placeholder docstring, rewritten at the end)
-/

namespace SNFCert.Roadmap.SubgroupBridge

open SNFCert.BC SNFCert.Roadmap.CharBridge

/-! ## 1. `lexLt` is a strict total order on lists of naturals -/

theorem lexLt_asymm : ∀ a b : List ℕ, lexLt a b = true → lexLt b a = false
  | [], [] => by simp [lexLt]
  | [], _ :: _ => by simp [lexLt]
  | _ :: _, [] => by simp [lexLt]
  | a :: s, b :: t => by
    intro h
    unfold lexLt at h ⊢
    by_cases hab : a < b
    · have : ¬ b < a := Nat.lt_asymm hab
      simp [hab, this]
    · by_cases hba : b < a
      · simp [hab, hba] at h
      · simp only [hab, hba, ite_false] at h ⊢
        exact lexLt_asymm s t h

theorem lexLt_trans : ∀ a b c : List ℕ, lexLt a b = true → lexLt b c = true → lexLt a c = true
  | [], _, [] => by intro _ h; cases ‹List ℕ› <;> simp [lexLt] at h
  | [], _, _ :: _ => by intro _ _; simp [lexLt]
  | _ :: _, _, [] => by
    intro h1 h2
    cases ‹List ℕ› with
    | nil => simp [lexLt] at h1
    | cons b t => simp [lexLt] at h2
  | a :: s, [], c :: u => by intro h1; simp [lexLt] at h1
  | a :: s, b :: t, c :: u => by
    intro h1 h2
    unfold lexLt at h1 h2 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · simp [Nat.lt_trans hab hbc]
      · by_cases hcb : c < b
        · simp [hbc, hcb] at h2
        · have : b = c := by omega
          subst this
          simp [hab]
    · by_cases hba : b < a
      · simp [hab, hba] at h1
      · have hba' : a = b := by omega
        subst hba'
        by_cases hbc : a < c
        · simp [hbc]
        · by_cases hcb : c < a
          · simp [hbc, hcb] at h2
          · simp only [hbc, hcb, ite_false] at h2 ⊢
            simp only [lt_irrefl, ite_false] at h1
            exact lexLt_trans s t u h1 h2

theorem lexLt_tricho : ∀ a b : List ℕ, lexLt a b = false → lexLt b a = false → a = b
  | [], [] => fun _ _ => rfl
  | [], _ :: _ => by intro h; simp [lexLt] at h
  | _ :: _, [] => by intro _ h; simp [lexLt] at h
  | a :: s, b :: t => by
    intro h1 h2
    unfold lexLt at h1 h2
    by_cases hab : a < b
    · simp [hab] at h1
    · by_cases hba : b < a
      · simp [hba] at h2
      · have : a = b := by omega
        subst this
        simp only [lt_irrefl, ite_false] at h1 h2
        rw [lexLt_tricho s t h1 h2]

theorem lexLt_irrefl (a : List ℕ) : lexLt a a = false := by
  by_contra h
  have h' : lexLt a a = true := by simpa using h
  have := lexLt_asymm a a h'
  rw [h'] at this
  cases this

/-! ## 2. Sorted insertion and adjacent de-duplication on `GSub`, keyed by `.2` -/

/-- `p ≤ q` for the sort key `.2`. -/
def Le2 (p q : GTab.GSub) : Prop := lexLt q.2 p.2 = false

theorem Le2.total (p q : GTab.GSub) : Le2 p q ∨ Le2 q p := by
  unfold Le2
  by_cases h : lexLt q.2 p.2 = true
  · exact Or.inr (lexLt_asymm _ _ h)
  · exact Or.inl (by simpa using h)

theorem Le2.trans {p q r : GTab.GSub} (h1 : Le2 p q) (h2 : Le2 q r) : Le2 p r := by
  unfold Le2 at *
  by_contra h
  have hrp : lexLt r.2 p.2 = true := by simpa using h
  by_cases hqr : lexLt q.2 r.2 = true
  · have := lexLt_trans _ _ _ hqr hrp
    rw [this] at h1; cases h1
  · have : q.2 = r.2 := lexLt_tricho _ _ (by simpa using hqr) h2
    rw [this] at h1
    rw [h1] at hrp; cases hrp

theorem Le2.eq {p q : GTab.GSub} (h1 : Le2 p q) (h2 : Le2 q p) : p.2 = q.2 :=
  lexLt_tricho _ _ h2 h1

/-- Sorted insertion preserves `Pairwise Le2`. -/
theorem pairwise_insertBy (x : GTab.GSub) :
    ∀ l : List GTab.GSub, l.Pairwise Le2 →
      (insertBy (fun a b => lexLt a.2 b.2) x l).Pairwise Le2
  | [] => by intro _; simp [insertBy]
  | y :: ys => by
    intro h
    rw [List.pairwise_cons] at h
    unfold insertBy
    by_cases hxy : lexLt x.2 y.2 = true
    · simp only [hxy, ite_true]
      rw [List.pairwise_cons, List.pairwise_cons]
      have hxy' : Le2 x y := lexLt_asymm _ _ hxy
      refine ⟨?_, ?_, h.2⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy'
        · exact hxy'.trans (h.1 z hz)
      · exact h.1
    · simp only [hxy, Bool.false_eq_true, ite_false]
      rw [List.pairwise_cons]
      refine ⟨?_, pairwise_insertBy x ys h.2⟩
      intro z hz
      rcases (mem_insertBy _ _ _ _).mp hz with rfl | hz
      · unfold Le2; simpa using hxy
      · exact h.1 z hz

theorem pairwise_foldr_insertBy :
    ∀ l : List GTab.GSub, (l.foldr (fun p acc => insertBy (fun a b => lexLt a.2 b.2) p acc) []).Pairwise Le2
  | [] => by simp
  | y :: t => by
    simp only [List.foldr_cons]
    exact pairwise_insertBy y _ (pairwise_foldr_insertBy t)

theorem mem_foldr_insertBy (l : List GTab.GSub) (x : GTab.GSub) :
    x ∈ l.foldr (fun p acc => insertBy (fun a b => lexLt a.2 b.2) p acc) [] ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons y t ih => simp only [List.foldr_cons, mem_insertBy, List.mem_cons, ih]

/-- `dedup` of a sorted list has pairwise different keys. -/
theorem nodup_dedup : ∀ l : List GTab.GSub, l.Pairwise Le2 →
    ((GTab.joinStep.dedup l).map Prod.snd).Nodup
  | [] => by intro _; simp [GTab.joinStep.dedup]
  | a :: l => by
    intro h
    cases l with
    | nil => simp [GTab.joinStep.dedup]
    | cons b t =>
      rw [List.pairwise_cons] at h
      have ih := nodup_dedup (b :: t) h.2
      unfold GTab.joinStep.dedup
      by_cases hab : (a.2 == b.2) = true
      · simp only [hab, ite_true]; exact ih
      · simp only [hab, Bool.false_eq_true, ite_false, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih⟩
        intro hmem
        obtain ⟨z, hz, hz2⟩ := List.mem_map.mp hmem
        have hz' := mem_of_mem_dedup _ _ hz
        have hb : Le2 a b := h.1 b List.mem_cons_self
        have hz3 : Le2 a z := h.1 z hz'
        -- `b ≤ z` (b is the head of the sorted tail)
        have hbz : Le2 b z := by
          rcases List.mem_cons.mp hz' with hzb | hzt
          · rw [hzb]; exact (Le2.total b b).elim id id
          · have := (List.pairwise_cons.mp h.2).1 z hzt
            exact this
        have hza : Le2 z a := by
          unfold Le2; rw [hz2]; exact lexLt_irrefl _
        have : a.2 = b.2 := by
          apply Le2.eq hb
          exact (Le2.trans hbz hza)
        exact hab (by simpa using this)

/-- every key of `l` survives in `dedup l`. -/
theorem key_mem_dedup : ∀ (l : List GTab.GSub) (x : GTab.GSub), x ∈ l →
    ∃ y ∈ GTab.joinStep.dedup l, y.2 = x.2
  | [], x => by simp
  | a :: l, x => by
    intro hx
    cases l with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨x, by simp [GTab.joinStep.dedup], rfl⟩
    | cons b t =>
      unfold GTab.joinStep.dedup
      by_cases hab : (a.2 == b.2) = true
      · simp only [hab, ite_true]
        rcases List.mem_cons.mp hx with hxa | hx'
        · obtain ⟨y, hy, hy2⟩ := key_mem_dedup (b :: t) b List.mem_cons_self
          exact ⟨y, hy, by rw [hy2, hxa]; exact (beq_iff_eq.mp hab).symm⟩
        · exact key_mem_dedup (b :: t) x hx'
      · simp only [hab, Bool.false_eq_true, ite_false]
        rcases List.mem_cons.mp hx with hxa | hx'
        · exact ⟨a, List.mem_cons_self, by rw [hxa]⟩
        · obtain ⟨y, hy, hy2⟩ := key_mem_dedup (b :: t) x hx'
          exact ⟨y, List.mem_cons_of_mem _ hy, hy2⟩


/-! ## 3. Table-level reachability (the subgroup generated by a list of generators) -/

section Table

variable {T : GTab}

theorem reach_mul (hT : T.IsGroupTab) {l : List ℕ} (hl : ∀ g ∈ l, g < T.size) {x y : ℕ}
    (hx : T.Reach l x) (hy : T.Reach l y) : T.Reach l (T.mul x y) := by
  induction hy with
  | one => rw [hT.mul_one x (hx.lt hT hl)]; exact hx
  | @step y' g hy' hg ih =>
    rw [← hT.mul_assoc x y' g (hx.lt hT hl) (hy'.lt hT hl) (hl g hg)]
    exact GTab.Reach.step ih hg

theorem reach_gen (hT : T.IsGroupTab) {l : List ℕ} (hl : ∀ g ∈ l, g < T.size) {g : ℕ} (hg : g ∈ l) :
    T.Reach l g := by
  have := GTab.Reach.step (GTab.Reach.one (T := T) (gens := l)) hg
  rwa [hT.one_mul g (hl g hg)] at this

/-- Replacing the generators `l` by `l'` with the same reachable set does not change what `l ++ [c]` reaches
(one direction). -/
theorem reach_append_le (hT : T.IsGroupTab) {l l' : List ℕ} (hl : ∀ g ∈ l, g < T.size)
    (hl' : ∀ g ∈ l', g < T.size) (h : ∀ x, T.Reach l x → T.Reach l' x) {c : ℕ} (hc : c < T.size)
    {x : ℕ} (hx : T.Reach (l ++ [c]) x) : T.Reach (l' ++ [c]) x := by
  have hl2 : ∀ g ∈ l' ++ [c], g < T.size := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hl' g hg
    · simp at hg; rw [hg]; exact hc
  have hl1 : ∀ g ∈ l ++ [c], g < T.size := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hl g hg
    · simp at hg; rw [hg]; exact hc
  induction hx with
  | one => exact GTab.Reach.one
  | @step y g hy hg ih =>
    rcases List.mem_append.mp hg with hg | hg
    · have h1 : T.Reach l' g := h g (reach_gen hT hl hg)
      exact reach_mul hT hl2 ih (Reach.mono (fun z hz => List.mem_append_left _ hz) h1)
    · have : g = c := by simpa using hg
      subst this
      exact GTab.Reach.step ih (by simp)

theorem reach_append_congr (hT : T.IsGroupTab) {l l' : List ℕ} (hl : ∀ g ∈ l, g < T.size)
    (hl' : ∀ g ∈ l', g < T.size) (h : ∀ x, T.Reach l x ↔ T.Reach l' x) {c : ℕ} (hc : c < T.size)
    (x : ℕ) : T.Reach (l ++ [c]) x ↔ T.Reach (l' ++ [c]) x :=
  ⟨reach_append_le hT hl hl' (fun y => (h y).mp) hc, reach_append_le hT hl' hl (fun y => (h y).mpr) hc⟩

/-- If `c` is already reachable, adding it as a generator changes nothing. -/
theorem reach_append_absorb (hT : T.IsGroupTab) {l : List ℕ} (hl : ∀ g ∈ l, g < T.size) {c : ℕ}
    (hc : c < T.size) (hrc : T.Reach l c) (x : ℕ) : T.Reach (l ++ [c]) x ↔ T.Reach l x := by
  refine ⟨fun hx => ?_, fun hx => Reach.mono (fun z hz => List.mem_append_left _ hz) hx⟩
  induction hx with
  | one => exact GTab.Reach.one
  | @step y g hy hg ih =>
    rcases List.mem_append.mp hg with hg | hg
    · exact GTab.Reach.step ih hg
    · have : g = c := by simpa using hg
      subst this
      exact reach_mul hT hl ih hrc

/-- A subgroup containing the generators contains everything reachable. -/
theorem reach_le {l : List ℕ} {P : ℕ → Prop} (hone : P T.one) (hmul : ∀ y g, P y → g ∈ l → P (T.mul y g))
    {x : ℕ} (hx : T.Reach l x) : P x := by
  induction hx with
  | one => exact hone
  | step _ hg ih => exact hmul _ _ ih hg

end Table

/-! ## 4. `cyclicReps` is duplicate free and hits every cyclic subgroup -/

/-- The step of the fold in `cyclicReps`. -/
def repStep (T : GTab) (acc : List ℕ × List (List ℕ)) (g : ℕ) : List ℕ × List (List ℕ) :=
  let C := T.closure [g]
  if acc.2.contains C then acc else (acc.1 ++ [g], acc.2 ++ [C])

theorem cyclicReps_eq (T : GTab) : T.cyclicReps = (T.elems.foldl (repStep T) ([], [])).1 := rfl

def RepInv (T : GTab) (acc : List ℕ × List (List ℕ)) : Prop :=
  acc.1.Nodup ∧ (∀ c ∈ acc.1, T.closure [c] ∈ acc.2) ∧ (∀ C ∈ acc.2, ∃ c ∈ acc.1, T.closure [c] = C)

theorem repStep_spec (T : GTab) (acc : List ℕ × List (List ℕ)) (g : ℕ) (h : RepInv T acc) :
    RepInv T (repStep T acc g) ∧ (∃ c ∈ (repStep T acc g).1, T.closure [c] = T.closure [g]) ∧
      (∀ c ∈ acc.1, c ∈ (repStep T acc g).1) ∧ (∀ c ∈ (repStep T acc g).1, c ∈ acc.1 ∨ c = g) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold repStep
  dsimp only
  by_cases hc : acc.2.contains (T.closure [g]) = true
  · simp only [hc, ite_true]
    obtain ⟨c, hc1, hc2⟩ := h3 _ (List.contains_iff_mem.mp hc)
    exact ⟨⟨h1, h2, h3⟩, ⟨c, hc1, hc2⟩, fun c hc => hc, fun c hc => Or.inl hc⟩
  · simp only [hc, Bool.false_eq_true, ite_false]
    have hg : g ∉ acc.1 := fun hg => hc (List.contains_iff_mem.mpr (h2 g hg))
    refine ⟨⟨?_, ?_, ?_⟩, ⟨g, by simp, rfl⟩, fun c hc => List.mem_append_left _ hc, ?_⟩
    · simp only [List.nodup_append, h1, List.nodup_singleton, true_and]
      intro a ha b hb hab
      simp at hb; subst hb; subst hab; exact hg ha
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact List.mem_append_left _ (h2 c hc)
      · simp at hc; subst hc; simp
    · intro C hC
      rcases List.mem_append.mp hC with hC | hC
      · obtain ⟨c, hc1, hc2⟩ := h3 C hC
        exact ⟨c, List.mem_append_left _ hc1, hc2⟩
      · simp at hC; subst hC; exact ⟨g, by simp, rfl⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact Or.inl hc
      · simp at hc; exact Or.inr hc

theorem reps_fold (T : GTab) : ∀ (l : List ℕ) (acc : List ℕ × List (List ℕ)), RepInv T acc →
    RepInv T (l.foldl (repStep T) acc) ∧
      (∀ g ∈ l, ∃ c ∈ (l.foldl (repStep T) acc).1, T.closure [c] = T.closure [g]) ∧
      (∀ c ∈ acc.1, c ∈ (l.foldl (repStep T) acc).1) ∧
      (∀ c ∈ (l.foldl (repStep T) acc).1, c ∈ acc.1 ∨ c ∈ l) := by
  intro l
  induction l with
  | nil => intro acc h; exact ⟨h, by simp, fun c hc => hc, fun c hc => Or.inl hc⟩
  | cons g t ih =>
    intro acc h
    obtain ⟨hs1, hs2, hs3, hs4⟩ := repStep_spec T acc g h
    obtain ⟨i1, i2, i3, i4⟩ := ih (repStep T acc g) hs1
    simp only [List.foldl_cons]
    refine ⟨i1, ?_, fun c hc => i3 c (hs3 c hc), ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨c, hc1, hc2⟩ := hs2
        exact ⟨c, i3 c hc1, hc2⟩
      · exact i2 x hx
    · intro c hc
      rcases i4 c hc with hc | hc
      · rcases hs4 c hc with hc | rfl
        · exact Or.inl hc
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ hc)

theorem cyclicReps_props (T : GTab) :
    T.cyclicReps.Nodup ∧ (∀ g, g < T.size → ∃ c ∈ T.cyclicReps, T.closure [c] = T.closure [g]) := by
  have h := reps_fold T T.elems ([], []) ⟨List.nodup_nil, by simp, by simp⟩
  rw [cyclicReps_eq]
  exact ⟨h.1.1, fun g hg => h.2.1 g (by simpa [GTab.elems] using hg)⟩

theorem cyclicReps_length_le (T : GTab) : T.cyclicReps.length ≤ T.size := by
  have hnd := (cyclicReps_props T).1
  have hsub : ∀ x ∈ T.cyclicReps, x ∈ T.elems := fun x hx => by
    simpa [GTab.elems] using cyclicReps_lt T x hx
  have := (List.Nodup.subperm hnd hsub).length_le
  simpa [GTab.elems] using this

/-! ## 5. One enumeration round (`joinStep`) -/

/-- The new tuples of a round. -/
def newOf (T : GTab) (reps : List ℕ) (S : List GTab.GSub) : List GTab.GSub :=
  S.flatMap fun p =>
    reps.filterMap fun c =>
      if p.2.contains c then none else some (p.1 ++ [c], T.closure (p.1 ++ [c]))

theorem joinStep_eq (T : GTab) (reps : List ℕ) (S : List GTab.GSub) :
    T.joinStep reps S = GTab.joinStep.dedup
      ((S ++ newOf T reps S).foldr (fun p acc => insertBy (fun a b => lexLt a.2 b.2) p acc) []) := rfl

theorem mem_joinStep {T : GTab} {reps : List ℕ} {S : List GTab.GSub} {q : GTab.GSub}
    (h : q ∈ T.joinStep reps S) : q ∈ S ++ newOf T reps S := by
  rw [joinStep_eq] at h
  exact (mem_foldr_insertBy _ _).mp (mem_of_mem_dedup _ _ h)

theorem cover_joinStep {T : GTab} {reps : List ℕ} {S : List GTab.GSub} {q : GTab.GSub}
    (h : q ∈ S ++ newOf T reps S) : ∃ q' ∈ T.joinStep reps S, q'.2 = q.2 := by
  rw [joinStep_eq]
  exact key_mem_dedup _ q ((mem_foldr_insertBy _ _).mpr h)

theorem nodup_joinStep (T : GTab) (reps : List ℕ) (S : List GTab.GSub) :
    ((T.joinStep reps S).map Prod.snd).Nodup := by
  rw [joinStep_eq]
  exact nodup_dedup _ (pairwise_foldr_insertBy _)

theorem mem_newOf {T : GTab} {reps : List ℕ} {S : List GTab.GSub} {q : GTab.GSub} :
    q ∈ newOf T reps S ↔ ∃ p ∈ S, ∃ c ∈ reps, p.2.contains c = false ∧
      q = (p.1 ++ [c], T.closure (p.1 ++ [c])) := by
  unfold newOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hq⟩
    rw [List.mem_filterMap] at hq
    obtain ⟨c, hc, h⟩ := hq
    by_cases hcc : p.2.contains c = true
    · rw [if_pos hcc] at h; cases h
    · simp only [hcc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨p, hp, c, hc, by simpa using hcc, h.symm⟩
  · rintro ⟨p, hp, c, hc, hcc, rfl⟩
    refine ⟨p, hp, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨c, hc, ?_⟩
    have : ¬ (p.2.contains c = true) := by rw [hcc]; exact Bool.false_ne_true
    rw [if_neg this]

/-- Invariant of the tuples `(generators, subgroup)`. -/
def GoodS (T : GTab) (reps : List ℕ) (S : List GTab.GSub) : Prop :=
  (∀ p ∈ S, (∀ g ∈ p.1, g ∈ reps) ∧ ∀ x, x ∈ p.2 ↔ T.Reach p.1 x) ∧ (S.map Prod.snd).Nodup

theorem goodS_joinStep {T : GTab} (hT : T.IsGroupTab) {reps : List ℕ} (hreps : ∀ c ∈ reps, c < T.size)
    {S : List GTab.GSub} (hS : GoodS T reps S) : GoodS T reps (T.joinStep reps S) := by
  refine ⟨fun q hq => ?_, nodup_joinStep T reps S⟩
  rcases List.mem_append.mp (mem_joinStep hq) with h | h
  · exact hS.1 q h
  · obtain ⟨p, hp, c, hc, -, rfl⟩ := mem_newOf.mp h
    obtain ⟨hp1, -⟩ := hS.1 p hp
    have hlt : ∀ g ∈ p.1 ++ [c], g < T.size := by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hreps g (hp1 g hg)
      · simp at hg; rw [hg]; exact hreps c hc
    refine ⟨?_, fun x => mem_closure_iff_reach hT hlt x⟩
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hp1 g hg
    · simp at hg; rw [hg]; exact hc

/-- After `j` rounds every subgroup generated by at most `j` representatives is present. -/
def Cov (T : GTab) (reps : List ℕ) (j : ℕ) (S : List GTab.GSub) : Prop :=
  ∀ ρ : List ℕ, (∀ c ∈ ρ, c ∈ reps) → ρ.length ≤ j → ∃ p ∈ S, ∀ x, x ∈ p.2 ↔ T.Reach ρ x

theorem Cov.mono {T : GTab} {reps : List ℕ} {i j : ℕ} {S : List GTab.GSub} (hij : i ≤ j)
    (h : Cov T reps j S) : Cov T reps i S :=
  fun ρ hρ hl => h ρ hρ (hl.trans hij)

theorem Cov.transfer {T : GTab} {reps : List ℕ} {j : ℕ} {S S' : List GTab.GSub}
    (hSS : ∀ q ∈ S', ∃ p ∈ S, p.2 = q.2) (h : Cov T reps j S') : Cov T reps j S := by
  intro ρ hρ hl
  obtain ⟨q, hq, hq2⟩ := h ρ hρ hl
  obtain ⟨p, hp, hp2⟩ := hSS q hq
  exact ⟨p, hp, fun x => by rw [hp2]; exact hq2 x⟩

theorem cov_joinStep {T : GTab} (hT : T.IsGroupTab) {reps : List ℕ} (hreps : ∀ c ∈ reps, c < T.size)
    {S : List GTab.GSub} (hS : GoodS T reps S) {j : ℕ} (hC : Cov T reps j S) :
    Cov T reps (j + 1) (T.joinStep reps S) := by
  intro ρ hρ hlen
  rcases List.eq_nil_or_concat ρ with rfl | ⟨ρ0, c, rfl⟩
  · obtain ⟨p, hp, hp2⟩ := hC [] (by simp) (by simp)
    obtain ⟨q, hq, hq2⟩ := cover_joinStep (T := T) (reps := reps) (List.mem_append_left _ hp)
    exact ⟨q, hq, fun x => by rw [hq2]; exact hp2 x⟩
  · simp only [List.concat_eq_append] at *
    have hρ0 : ∀ x ∈ ρ0, x ∈ reps := fun x hx => hρ x (List.mem_append_left _ hx)
    have hcr : c ∈ reps := hρ c (by simp)
    have hlen0 : ρ0.length ≤ j := by simp at hlen; omega
    obtain ⟨p, hp, hp2⟩ := hC ρ0 hρ0 hlen0
    obtain ⟨hp1, hp3⟩ := hS.1 p hp
    have hlt0 : ∀ g ∈ ρ0, g < T.size := fun g hg => hreps g (hρ0 g hg)
    have hltp : ∀ g ∈ p.1, g < T.size := fun g hg => hreps g (hp1 g hg)
    by_cases hc : p.2.contains c = true
    · have hcm : c ∈ p.2 := List.contains_iff_mem.mp hc
      obtain ⟨q, hq, hq2⟩ := cover_joinStep (T := T) (reps := reps) (List.mem_append_left _ hp)
      refine ⟨q, hq, fun x => ?_⟩
      rw [hq2, hp2 x]
      exact (reach_append_absorb hT hlt0 (hreps c hcr) ((hp2 c).mp hcm) x).symm
    · have hc' : p.2.contains c = false := by simpa using hc
      have hmem : (p.1 ++ [c], T.closure (p.1 ++ [c])) ∈ newOf T reps S :=
        mem_newOf.mpr ⟨p, hp, c, hcr, hc', rfl⟩
      obtain ⟨q, hq, hq2⟩ := cover_joinStep (T := T) (reps := reps) (List.mem_append_right _ hmem)
      refine ⟨q, hq, fun x => ?_⟩
      rw [hq2]
      have hltpc : ∀ g ∈ p.1 ++ [c], g < T.size := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hltp g hg
        · simp at hg; rw [hg]; exact hreps c hcr
      show x ∈ T.closure (p.1 ++ [c]) ↔ _
      rw [mem_closure_iff_reach hT hltpc]
      exact reach_append_congr hT hltp hlt0 (fun y => (hp3 y).symm.trans (hp2 y)) (hreps c hcr) x

/-- A list with no duplicates that is included in `l'` which is not longer, equals it as a set. -/
theorem subset_of_nodup_length {α : Type} [DecidableEq α] {l l' : List α} (hl : l.Nodup)
    (hsub : ∀ x ∈ l, x ∈ l') (hlen : l'.length ≤ l.length) : ∀ x ∈ l', x ∈ l := by
  have hs : l.toFinset ⊆ l'.toFinset := by intro y hy; simpa using hsub y (by simpa using hy)
  have hc : l'.toFinset.card ≤ l.toFinset.card := by
    rw [List.toFinset_card_of_nodup hl]
    exact (List.toFinset_card_le l').trans hlen
  have := Finset.eq_of_subset_of_card_le hs hc
  intro x hx
  have hx' : x ∈ l'.toFinset := by simpa using hx
  rw [← this] at hx'
  simpa using hx'

/-- A stable round: if `joinStep` adds no new subgroup, then every number of generators is covered. -/
theorem cov_stable {T : GTab} (hT : T.IsGroupTab) {reps : List ℕ} (hreps : ∀ c ∈ reps, c < T.size)
    {S : List GTab.GSub} (hS : GoodS T reps S) (hfix : ∀ q ∈ T.joinStep reps S, ∃ p ∈ S, p.2 = q.2)
    {j : ℕ} (hC : Cov T reps j S) : ∀ m, Cov T reps m S := by
  intro m
  induction m with
  | zero => exact hC.mono (Nat.zero_le _)
  | succ m ih => exact Cov.transfer hfix (cov_joinStep hT hreps hS ih)

theorem go_cov {T : GTab} (hT : T.IsGroupTab) {reps : List ℕ} (hreps : ∀ c ∈ reps, c < T.size)
    (N : ℕ) : ∀ (f j : ℕ) (S : List GTab.GSub), GoodS T reps S → Cov T reps j S → N ≤ j + f →
      Cov T reps N (GTab.subgroups.go T reps f S) := by
  intro f
  induction f with
  | zero => intro j S _ hC hN; exact hC.mono (by omega)
  | succ f ih =>
    intro j S hS hC hN
    show Cov T reps N (let S' := T.joinStep reps S
      if S'.length == S.length then S else GTab.subgroups.go T reps f S')
    dsimp only
    by_cases hlen : ((T.joinStep reps S).length == S.length) = true
    · rw [if_pos hlen]
      have hl : (T.joinStep reps S).length = S.length := by simpa using hlen
      have hsub : ∀ x ∈ S.map Prod.snd, x ∈ (T.joinStep reps S).map Prod.snd := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, hq, hq2⟩ := cover_joinStep (T := T) (reps := reps) (List.mem_append_left _ hp)
        exact List.mem_map.mpr ⟨q, hq, hq2⟩
      have hback := subset_of_nodup_length hS.2 hsub (by simp [hl])
      have hfix : ∀ q ∈ T.joinStep reps S, ∃ p ∈ S, p.2 = q.2 := by
        intro q hq
        obtain ⟨p, hp, hp2⟩ := List.mem_map.mp (hback q.2 (List.mem_map_of_mem hq))
        exact ⟨p, hp, hp2⟩
      exact cov_stable hT hreps hS hfix hC N
    · rw [if_neg hlen]
      exact ih (j + 1) _ (goodS_joinStep hT hreps hS) (cov_joinStep hT hreps hS hC) (by omega)

/-! ## 6. The whole enumeration (table level) -/

theorem goodS_init (T : GTab) (reps : List ℕ) : GoodS T reps [([], [T.one])] := by
  refine ⟨?_, by simp⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  refine ⟨by simp, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · simp at hx; subst hx; exact GTab.Reach.one
  · simp [reach_nil hx]

theorem cov_init (T : GTab) (reps : List ℕ) : Cov T reps 0 [([], [T.one])] := by
  intro ρ _ hl
  have : ρ = [] := List.length_eq_zero_iff.mp (by omega)
  subst this
  refine ⟨([], [T.one]), by simp, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · simp at hx; subst hx; exact GTab.Reach.one
  · simp [reach_nil hx]

/-- **Table-level completeness.**  For every list `ρ` of cyclic representatives (at most `|G|` of them) there is a
subgroup in the enumeration whose members are exactly the elements reachable from `ρ`. -/
theorem subgroups_cover (T : GTab) (hT : T.IsGroupTab) (ρ : List ℕ) (hρ : ∀ c ∈ ρ, c ∈ T.cyclicReps)
    (hlen : ρ.length ≤ T.size) : ∃ H ∈ T.subgroups, ∀ x, x ∈ H ↔ T.Reach ρ x := by
  have h := go_cov hT (cyclicReps_lt T) T.size T.size 0 [([], [T.one])] (goodS_init T _) (cov_init T _)
    (by omega)
  obtain ⟨p, hp, hp2⟩ := h ρ hρ hlen
  refine ⟨p.2, ?_, hp2⟩
  unfold GTab.subgroups
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

/-! ## 7. Completeness for a Mathlib group -/

section GroupLayer

variable {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G)

/-- `c` is the index of an element of `Hs`. -/
def InHs (Hs : Subgroup G) (c : ℕ) : Prop := ∃ h : c < E.els.length, E.els[c]'h ∈ Hs

theorem inHs_idx {Hs : Subgroup G} (g : G) : InHs E Hs (idx E g) ↔ g ∈ Hs := by
  constructor
  · rintro ⟨h, hm⟩
    have := els_idx E g
    rwa [this] at hm
  · intro hg
    exact ⟨idx_lt E g, by rw [els_idx E g]; exact hg⟩

theorem inHs_one (Hs : Subgroup G) : InHs E Hs E.tab.one := by
  rw [idx_one]; exact (inHs_idx E 1).mpr Hs.one_mem

theorem inHs_mul {Hs : Subgroup G} {a b : ℕ} (ha : InHs E Hs a) (hb : InHs E Hs b) :
    InHs E Hs (E.tab.mul a b) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨h, h'⟩ := E.tab_spec a b ha1 hb1
  exact ⟨h, by rw [h']; exact Hs.mul_mem ha2 hb2⟩

theorem inHs_lt {Hs : Subgroup G} {a : ℕ} (ha : InHs E Hs a) : a < E.tab.size := ha.1

open Classical in
/-- The representatives of cyclic subgroups that lie in `Hs`. -/
noncomputable def repsIn (Hs : Subgroup G) : List ℕ := E.tab.cyclicReps.filter fun c => decide (InHs E Hs c)

theorem mem_repsIn {Hs : Subgroup G} {c : ℕ} : c ∈ repsIn E Hs ↔ c ∈ E.tab.cyclicReps ∧ InHs E Hs c := by
  classical
  unfold repsIn
  simp

/-- The elements reachable from the representatives lying in `Hs` are exactly the elements of `Hs`. -/
theorem reach_repsIn_iff (Hs : Subgroup G) (x : ℕ) : E.tab.Reach (repsIn E Hs) x ↔ InHs E Hs x := by
  have hT := E.isGroupTab
  constructor
  · intro h
    exact reach_le (P := InHs E Hs) (inHs_one E Hs)
      (fun y g hy hg => inHs_mul E hy ((mem_repsIn E).mp hg).2) h
  · intro hx
    have hxl : x < E.tab.size := inHs_lt E hx
    obtain ⟨c, hc, hcl⟩ := (cyclicReps_props E.tab).2 x hxl
    have hcl' : c < E.tab.size := cyclicReps_lt E.tab c hc
    have hx1 : ∀ g ∈ [x], g < E.tab.size := by simp [hxl]
    have hc1 : ∀ g ∈ [c], g < E.tab.size := by simp [hcl']
    have hxx : x ∈ E.tab.closure [x] :=
      (mem_closure_iff_reach hT hx1 x).mpr (reach_gen hT hx1 (by simp))
    have hcc : c ∈ E.tab.closure [c] :=
      (mem_closure_iff_reach hT hc1 c).mpr (reach_gen hT hc1 (by simp))
    -- `x ∈ ⟨c⟩` and `c ∈ ⟨x⟩`
    have hxc : E.tab.Reach [c] x := by
      rw [← mem_closure_iff_reach hT hc1, hcl]; exact hxx
    have hcx : E.tab.Reach [x] c := by
      rw [← mem_closure_iff_reach hT hx1, ← hcl]; exact hcc
    have hcH : InHs E Hs c :=
      reach_le (P := InHs E Hs) (inHs_one E Hs)
        (fun y g hy hg => by
          have : g = x := by simpa using hg
          rw [this]; exact inHs_mul E hy hx) hcx
    exact Reach.mono (l := [c]) (fun z hz => by
      have : z = c := by simpa using hz
      rw [this]; exact (mem_repsIn E).mpr ⟨hc, hcH⟩) hxc

/-- **REVIEW — completeness of the subgroup enumeration (task B4).**  For every Lean subgroup `Hs : Subgroup G`
of the enumerated finite group, `E.tab.subgroups` contains an index list `H` that *is* `Hs`
(`IsListOf E H Hs`: `H` is duplicate free, consists of valid indices, and `g ∈ Hs ↔ idx g ∈ H`).

*How it matches "all subgroups of G":* together with soundness (`exists_subgroup_of_mem_subgroups` in `CharBridge`:
every listed `H` is the list of some Lean subgroup) this says the set `{Hs | ∃ H ∈ subgroups, IsListOf E H Hs}` is all
of `Subgroup G`, so the model's sum over `T.subgroups` ranges over exactly the subgroups of `G`. -/
theorem subgroups_complete (Hs : Subgroup G) : ∃ H ∈ E.tab.subgroups, IsListOf E H Hs := by
  have hT := E.isGroupTab
  have hρ : ∀ c ∈ repsIn E Hs, c ∈ E.tab.cyclicReps := fun c hc => ((mem_repsIn E).mp hc).1
  have hlen : (repsIn E Hs).length ≤ E.tab.size :=
    (List.length_filter_le _ _).trans (cyclicReps_length_le E.tab)
  obtain ⟨H, hH, hmem⟩ := subgroups_cover E.tab hT _ hρ hlen
  obtain ⟨hnd, hlt, -⟩ := subgroups_spec E.tab hT H hH
  refine ⟨H, hH, hnd, hlt, fun g => ?_⟩
  rw [hmem, reach_repsIn_iff, inHs_idx]

end GroupLayer

/-! ## 8. Uniqueness: `T.subgroups` lists every subgroup exactly once -/

theorem go_goodS {T : GTab} (hT : T.IsGroupTab) {reps : List ℕ} (hreps : ∀ c ∈ reps, c < T.size) :
    ∀ (f : ℕ) (S : List GTab.GSub), GoodS T reps S → GoodS T reps (GTab.subgroups.go T reps f S) := by
  intro f
  induction f with
  | zero => intro S hS; exact hS
  | succ f ih =>
    intro S hS
    show GoodS T reps (let S' := T.joinStep reps S
      if S'.length == S.length then S else GTab.subgroups.go T reps f S')
    dsimp only
    split_ifs
    · exact hS
    · exact ih _ (goodS_joinStep hT hreps hS)

/-- The enumeration has no repeated entry. -/
theorem subgroups_nodup (T : GTab) (hT : T.IsGroupTab) : T.subgroups.Nodup := by
  have h := go_goodS hT (cyclicReps_lt T) T.size [([], [T.one])] (goodS_init T _)
  exact h.2

theorem closure_go_sorted (T : GTab) (gens : List ℕ) :
    ∀ (f : ℕ) (S : List ℕ), S.Pairwise (· < ·) → (GTab.closure.go T gens f S).Pairwise (· < ·) := by
  intro f
  induction f with
  | zero => intro S h; exact h
  | succ f ih =>
    intro S h
    show (let S' := T.elems.filter fun y =>
        S.contains y || S.any fun x => gens.any fun g => T.mul x g == y
      if S'.length == S.length then S else GTab.closure.go T gens f S').Pairwise (· < ·)
    dsimp only
    split_ifs
    · exact h
    · exact ih _ (List.Pairwise.filter _ List.pairwise_lt_range)

theorem closure_sorted (T : GTab) (gens : List ℕ) : (T.closure gens).Pairwise (· < ·) :=
  closure_go_sorted T gens _ _ (by simp)

/-- Every listed subgroup is a strictly increasing list of indices. -/
theorem subgroups_sorted (T : GTab) : ∀ H ∈ T.subgroups, H.Pairwise (· < ·) := by
  intro H hH
  unfold GTab.subgroups at hH
  dsimp only at hH
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hH
  have hgood := subgroups_go_good T T.cyclicReps (cyclicReps_lt T) T.size [([], [T.one])]
    (by intro q hq; simp at hq; subst hq; exact ⟨by simp, Or.inl rfl⟩) p hp
  obtain ⟨-, h | h⟩ := hgood
  · rw [h]; simp
  · rw [h]; exact closure_sorted T p.1

section Unique

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G}

/-- `IsListOf` determines the Lean subgroup. -/
theorem listOf_subgroup_unique {H : List ℕ} {Hs Hs' : Subgroup G} (h : IsListOf E H Hs)
    (h' : IsListOf E H Hs') : Hs = Hs' := by
  ext g
  rw [h.mem_iff, h'.mem_iff]

/-- `IsListOf` determines a *sorted* list. -/
theorem listOf_list_unique {H H' : List ℕ} {Hs : Subgroup G} (h : IsListOf E H Hs)
    (h' : IsListOf E H' Hs) (hs : H.Pairwise (· < ·)) (hs' : H'.Pairwise (· < ·)) : H = H' := by
  have hmem : ∀ x, x ∈ H ↔ x ∈ H' := by
    intro x
    constructor
    · intro hx
      have hxl := h.lt x hx
      have : E.els[x] ∈ Hs := (h.mem_iff _).mpr (by rw [idx_els E x hxl]; exact hx)
      have := (h'.mem_iff _).mp this
      rwa [idx_els E x hxl] at this
    · intro hx
      have hxl := h'.lt x hx
      have : E.els[x] ∈ Hs := (h'.mem_iff _).mpr (by rw [idx_els E x hxl]; exact hx)
      have := (h.mem_iff _).mp this
      rwa [idx_els E x hxl] at this
  have hperm : H.Perm H' := (List.perm_ext_iff_of_nodup h.nodup h'.nodup).mpr hmem
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by omega) hs hs' hperm

/-- **`T.subgroups` is exactly the set of (sorted index lists of) the subgroups of `G`.**
`H ∈ T.subgroups` iff `H` is a strictly increasing list that is the list of a Lean subgroup. -/
theorem mem_subgroups_iff {H : List ℕ} :
    H ∈ E.tab.subgroups ↔ H.Pairwise (· < ·) ∧ ∃ Hs : Subgroup G, IsListOf E H Hs := by
  constructor
  · intro hH
    exact ⟨subgroups_sorted E.tab H hH, exists_subgroup_of_mem_subgroups E hH⟩
  · rintro ⟨hs, Hs, hL⟩
    obtain ⟨H', hH', hL'⟩ := subgroups_complete E Hs
    rw [listOf_list_unique hL hL' hs (subgroups_sorted E.tab H' hH')]
    exact hH'

/-- **The number of subgroups of `G` is the length of `T.subgroups`.** -/
theorem natCard_subgroup_eq_length : Nat.card (Subgroup G) = E.tab.subgroups.length := by
  classical
  let f : Subgroup G → {H // H ∈ E.tab.subgroups} :=
    fun Hs => ⟨(subgroups_complete E Hs).choose, (subgroups_complete E Hs).choose_spec.1⟩
  have hf : ∀ Hs, IsListOf E (f Hs).1 Hs := fun Hs => (subgroups_complete E Hs).choose_spec.2
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := hf a
    have h2 := hf b
    rw [hab] at h1
    exact listOf_subgroup_unique h1 h2
  have hsurj : Function.Surjective f := by
    rintro ⟨H, hH⟩
    obtain ⟨Hs, hL⟩ := exists_subgroup_of_mem_subgroups E hH
    refine ⟨Hs, Subtype.ext ?_⟩
    exact listOf_list_unique (hf Hs) hL (subgroups_sorted _ _ (f Hs).2)
      (subgroups_sorted _ _ hH)
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij)]
  have : Nat.card {H // H ∈ E.tab.subgroups} = E.tab.subgroups.toFinset.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (by simp))
  rw [this, List.toFinset_card_of_nodup (subgroups_nodup _ E.isGroupTab)]

end Unique

/-! ## 9. Kernel-checked instances (the known numbers of subgroups) -/

theorem natCard_subgroup_S3 : Nat.card (Subgroup (Equiv.Perm (Fin 3))) = 6 := by
  rw [natCard_subgroup_eq_length (E := s3E)]
  decide +kernel

theorem natCard_subgroup_C3 : Nat.card (Subgroup (Multiplicative (ZMod 3))) = 2 := by
  rw [natCard_subgroup_eq_length (E := c3E)]
  decide +kernel

end SNFCert.Roadmap.SubgroupBridge

#print axioms SNFCert.Roadmap.SubgroupBridge.subgroups_cover
#print axioms SNFCert.Roadmap.SubgroupBridge.subgroups_complete
#print axioms SNFCert.Roadmap.SubgroupBridge.mem_subgroups_iff
#print axioms SNFCert.Roadmap.SubgroupBridge.natCard_subgroup_eq_length
#print axioms SNFCert.Roadmap.SubgroupBridge.natCard_subgroup_S3
#print axioms SNFCert.Roadmap.SubgroupBridge.natCard_subgroup_C3
