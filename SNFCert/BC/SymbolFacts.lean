import SNFCert.BC.Model
import SNFCert.BC.SideCondition
import SNFCert.BC.Declarative

/-!
# Subgroups and symbols of the model are well-behaved; the (B2) side condition for symbols (task C9, T3)

For the multiplication table `E.tab` of a `GroupEnum` (`GroupEnum.isGroupTab`: closed, associative, `T.one` is the
identity — all derived from `GroupEnum.tab_spec` and the group axioms of `G`):

* `closure_spec`    : `T.closure gens` is duplicate-free, contains `1`, and is closed under the table multiplication
  (the fixpoint iteration of `closure` really reaches the closure: fuel `|G|` suffices);
* `subgroups_spec`  : every `H ∈ T.subgroups` is duplicate-free, inside `[0,|G|)` and closed under multiplication;
* `symbol_spec`     : every symbol `s` has `s.H ∈ T.subgroups` and all `b ∈ s.β` satisfy `isHom`;
* `side_condition_iff` (**T3**): for a symbol `s` and positions `i, j`, "some `b_k ∈ ⟨b_i − b_j⟩`" (code) iff
  "`β|_{ker δ}` has a zero entry" (paper (4.2) / spec §1);
* `declRelsP_eq`, `BCModel.equivDeclP`: the declarative relations with the paper's wording of the side condition
  generate the same lattice, so `BCModel n E` is the quotient by (C), (V), (B2) exactly as in the spec.

Not proved **in this file**: that `T.subgroups` contains *all* subgroups (completeness), nor that `T.chars` contains all
characters.  (Both are proved later, in general for every `E : GroupEnum G`, by `SNFCert/Roadmap/SubgroupBridge.lean`
(`subgroups_complete`, task B4) and `SNFCert/Roadmap/CharBridge.lean` (`toCircle_surjective`, `chars_bridge`, task B3);
`SNFCert/Roadmap/BridgeGeneral.lean` (`bridge_general`, task B6c) assembles them into the isomorphism of the model with the
abstract `BC_n(G)`.  Nothing in this file depends on those results.)
-/

namespace SNFCert.BC

/-- The properties of the multiplication table of a group that the proofs about subgroups use. -/
structure GTab.IsGroupTab (T : GTab) : Prop where
  mul_lt : ∀ i j, i < T.size → j < T.size → T.mul i j < T.size
  mul_assoc : ∀ i j k, i < T.size → j < T.size → k < T.size →
    T.mul (T.mul i j) k = T.mul i (T.mul j k)
  one_lt : T.one < T.size
  one_mul : ∀ x, x < T.size → T.mul T.one x = x
  mul_one : ∀ x, x < T.size → T.mul x T.one = x

theorem GroupEnum.isGroupTab {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) :
    E.tab.IsGroupTab := by
  have hsize : E.tab.size = E.els.length := rfl
  have inj : ∀ i j (hi : i < E.els.length) (hj : j < E.els.length), E.els[i] = E.els[j] → i = j := by
    intro i j hi hj h
    exact (E.nodup.getElem_inj_iff).mp h
  have spec : ∀ i j (hi : i < E.els.length) (hj : j < E.els.length),
      ∃ h : E.tab.mul i j < E.els.length, E.els[E.tab.mul i j] = E.els[i] * E.els[j] :=
    fun i j hi hj => E.tab_spec i j hi hj
  -- identity
  have h1mem : (1 : G) ∈ E.els := E.complete 1
  set e := E.els.idxOf (1 : G) with he
  have helt : e < E.els.length := List.idxOf_lt_length_iff.mpr h1mem
  have hel1 : E.els[e] = 1 := List.getElem_idxOf helt
  have hone_mul : ∀ x, x < E.els.length → E.tab.mul e x = x := by
    intro x hx
    obtain ⟨h, h'⟩ := spec e x helt hx
    apply inj _ _ h hx
    rw [h', hel1, one_mul]
  have hmul_one : ∀ x, x < E.els.length → E.tab.mul x e = x := by
    intro x hx
    obtain ⟨h, h'⟩ := spec x e hx helt
    apply inj _ _ h hx
    rw [h', hel1, mul_one]
  have hone : E.tab.one = e := by
    unfold GTab.one
    rcases hf : E.tab.elems.find? (fun i => E.tab.elems.all fun j => E.tab.mul i j == j) with _ | i0
    · exfalso
      rw [List.find?_eq_none] at hf
      apply hf e (by simpa [GTab.elems, hsize] using helt)
      simp only [List.all_eq_true, beq_iff_eq, GTab.elems, List.mem_range]
      intro j hj
      exact hone_mul j (by simpa [hsize] using hj)
    · have hp := List.find?_some hf
      have hm : i0 ∈ E.tab.elems := List.mem_of_find?_eq_some hf
      simp only [List.all_eq_true, beq_iff_eq, GTab.elems, List.mem_range] at hp hm
      have hi0 : i0 < E.els.length := by simpa [hsize] using hm
      have := hp e (by simpa [hsize] using helt)
      rw [hmul_one i0 hi0] at this
      simp [this]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    exact (spec i j hi hj).1
  · intro i j k hi hj hk
    obtain ⟨hij, h1⟩ := spec i j hi hj
    obtain ⟨hjk, h2⟩ := spec j k hj hk
    obtain ⟨h3, h3'⟩ := spec (E.tab.mul i j) k hij hk
    obtain ⟨h4, h4'⟩ := spec i (E.tab.mul j k) hi hjk
    apply inj _ _ h3 h4
    rw [h3', h4', h1, h2, mul_assoc]
  · rw [hone]; exact helt
  · intro x hx; rw [hone]; exact hone_mul x hx
  · intro x hx; rw [hone]; exact hmul_one x hx


/-! ## `closure` is a submonoid (hence a subgroup) -/

/-- The elements reachable from `1` by right multiplication with generators. -/
inductive GTab.Reach (T : GTab) (gens : List ℕ) : ℕ → Prop
  | one : GTab.Reach T gens T.one
  | step {y g : ℕ} : GTab.Reach T gens y → g ∈ gens → GTab.Reach T gens (T.mul y g)

theorem GTab.Reach.lt {T : GTab} (hT : T.IsGroupTab) {gens : List ℕ} (hg : ∀ g ∈ gens, g < T.size)
    {x : ℕ} (h : T.Reach gens x) : x < T.size := by
  induction h with
  | one => exact hT.one_lt
  | step hy hgm ih => exact hT.mul_lt _ _ ih (hg _ hgm)

/-- Nodup + subset + same length gives the reverse inclusion. -/
theorem subset_of_length_eq {l l' : List ℕ} (hl : l.Nodup) (hl' : l'.Nodup) (hsub : ∀ x ∈ l, x ∈ l')
    (hlen : l'.length = l.length) : ∀ x ∈ l', x ∈ l := by
  classical
  have hs : l.toFinset ⊆ l'.toFinset := by intro y hy; simpa using hsub y (by simpa using hy)
  have hc : l'.toFinset.card ≤ l.toFinset.card := by
    rw [List.toFinset_card_of_nodup hl', List.toFinset_card_of_nodup hl, hlen]
  have := Finset.eq_of_subset_of_card_le hs hc
  intro x hx
  have hx' : x ∈ l'.toFinset := by simpa using hx
  rw [← this] at hx'
  simpa using hx'

theorem closure_go_spec (T : GTab) (hT : T.IsGroupTab) (gens : List ℕ)
    (hg : ∀ g ∈ gens, g < T.size) :
    ∀ (f : ℕ) (S : List ℕ), S.Nodup → (∀ x ∈ S, T.Reach gens x) → T.one ∈ S →
      T.size ≤ S.length + f →
      (GTab.closure.go T gens f S).Nodup ∧ T.one ∈ GTab.closure.go T gens f S ∧
      (∀ x ∈ GTab.closure.go T gens f S, T.Reach gens x) ∧
      (∀ x ∈ GTab.closure.go T gens f S, ∀ g ∈ gens, T.mul x g ∈ GTab.closure.go T gens f S) := by
  intro f
  induction f with
  | zero =>
    intro S hnd hR hone hlen
    simp only [GTab.closure.go]
    refine ⟨hnd, hone, hR, ?_⟩
    -- S contains every element below `size`
    have hall : ∀ y, y < T.size → y ∈ S := by
      intro y hy
      have hnd' : T.elems.Nodup := List.nodup_range
      have hsub : ∀ x ∈ S, x ∈ T.elems := fun x hx => by
        simpa [GTab.elems] using (hR x hx).lt hT hg
      have hle : S.length ≤ T.size := by
        have := (List.Nodup.subperm hnd hsub).length_le
        simpa [GTab.elems] using this
      have := subset_of_length_eq (l := S) (l' := T.elems) hnd hnd' hsub (by
          simp only [GTab.elems, List.length_range]; omega)
      exact this y (by simpa [GTab.elems] using hy)
    intro x hx g hgm
    exact hall _ (hT.mul_lt _ _ ((hR x hx).lt hT hg) (hg g hgm))
  | succ f ih =>
    intro S hnd hR hone hlen
    set S' := T.elems.filter fun y => S.contains y || S.any fun x => gens.any fun g => T.mul x g == y
      with hS'
    have hmem : ∀ y, y ∈ S' ↔ y < T.size ∧ (y ∈ S ∨ ∃ x ∈ S, ∃ g ∈ gens, T.mul x g = y) := by
      intro y
      simp only [hS', List.mem_filter, GTab.elems, List.mem_range, Bool.or_eq_true,
        List.contains_iff_mem, List.any_eq_true, beq_iff_eq]
    have hnd' : S'.Nodup := List.Nodup.filter _ List.nodup_range
    have hSS' : ∀ x ∈ S, x ∈ S' := by
      intro x hx; exact (hmem x).mpr ⟨(hR x hx).lt hT hg, Or.inl hx⟩
    have hR' : ∀ x ∈ S', T.Reach gens x := by
      intro y hy
      rcases (hmem y).mp hy with ⟨-, h | ⟨x, hx, g, hgm, rfl⟩⟩
      · exact hR y h
      · exact GTab.Reach.step (hR x hx) hgm
    simp only [GTab.closure.go]
    by_cases hlen' : (S'.length == S.length) = true
    · rw [if_pos hlen']
      have hS'S := subset_of_length_eq hnd hnd' hSS' (by simpa using hlen')
      refine ⟨hnd, hone, hR, ?_⟩
      intro x hx g hgm
      exact hS'S _ ((hmem _).mpr ⟨hT.mul_lt _ _ ((hR x hx).lt hT hg) (hg g hgm),
        Or.inr ⟨x, hx, g, hgm, rfl⟩⟩)
    · rw [if_neg hlen']
      have hle : S.length ≤ S'.length := (List.Nodup.subperm hnd hSS').length_le
      have hne : S'.length ≠ S.length := by simpa using hlen'
      exact ih S' hnd' hR' (hSS' _ hone) (by omega)

/-- `T.closure gens` is duplicate-free, contains `1`, consists of reachable elements, and is closed under
the table multiplication. -/
theorem closure_spec (T : GTab) (hT : T.IsGroupTab) (gens : List ℕ) (hg : ∀ g ∈ gens, g < T.size) :
    (T.closure gens).Nodup ∧ T.one ∈ T.closure gens ∧
      (∀ x ∈ T.closure gens, ∀ y ∈ T.closure gens, T.mul x y ∈ T.closure gens) := by
  have h := closure_go_spec T hT gens hg T.size [T.one] (List.nodup_singleton _)
    (by intro x hx; simp at hx; subst hx; exact GTab.Reach.one) (by simp) (by simp)
  obtain ⟨hnd, hone, hR, hclosed⟩ := h
  have hC : T.closure gens = GTab.closure.go T gens T.size [T.one] := rfl
  rw [hC]
  refine ⟨hnd, hone, ?_⟩
  intro x hx y hy
  have hxl : x < T.size := (hR x hx).lt hT hg
  have key : ∀ y, T.Reach gens y → T.mul x y ∈ GTab.closure.go T gens T.size [T.one] := by
    intro y hry
    induction hry with
    | one => rw [hT.mul_one x hxl]; exact hx
    | @step y' g hr' hgm ih =>
      rw [← hT.mul_assoc x y' g hxl (hr'.lt hT hg) (hg g hgm)]
      exact hclosed _ ih g hgm
  exact key y (hR y hy)


/-! ## Members of the lists built by sorting and de-duplicating -/

theorem mem_insertBy {α : Type} (lt : α → α → Bool) (y x : α) (l : List α) :
    x ∈ insertBy lt y l ↔ x = y ∨ x ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons z t ih =>
    unfold insertBy
    by_cases h : lt y z = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]; tauto

theorem mem_sortBy {α : Type} (lt : α → α → Bool) (l : List α) (x : α) : x ∈ sortBy lt l ↔ x ∈ l := by
  unfold sortBy
  induction l with
  | nil => simp
  | cons y t ih => simp only [List.foldr_cons, mem_insertBy, List.mem_cons, ih]

theorem mem_of_mem_dedupAdj {α : Type} [BEq α] (l : List α) (x : α) (h : x ∈ dedupAdj l) : x ∈ l := by
  induction l with
  | nil => simp [dedupAdj] at h
  | cons a t ih =>
    cases t with
    | nil => simpa [dedupAdj] using h
    | cons b t' =>
      unfold dedupAdj at h
      by_cases hab : (a == b) = true
      · simp only [hab, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)
      · simp only [hab, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_mem_dedup (l : List GTab.GSub) (x : GTab.GSub) (h : x ∈ GTab.joinStep.dedup l) : x ∈ l := by
  induction l with
  | nil => simp [GTab.joinStep.dedup] at h
  | cons a t ih =>
    cases t with
    | nil => simpa [GTab.joinStep.dedup] using h
    | cons b t' =>
      unfold GTab.joinStep.dedup at h
      by_cases hab : (a.2 == b.2) = true
      · simp only [hab, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)
      · simp only [hab, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)

/-! ## Every subgroup of `T.subgroups` is a duplicate-free submonoid -/

/-- Shape of the entries of the subgroup enumeration. -/
def GTab.GoodSub (T : GTab) (p : GTab.GSub) : Prop :=
  (∀ g ∈ p.1, g < T.size) ∧ (p.2 = [T.one] ∨ p.2 = T.closure p.1)

theorem joinStep_good (T : GTab) (reps : List ℕ) (hreps : ∀ c ∈ reps, c < T.size)
    (S : List GTab.GSub) (hS : ∀ p ∈ S, T.GoodSub p) : ∀ p ∈ T.joinStep reps S, T.GoodSub p := by
  intro p hp
  unfold GTab.joinStep at hp
  dsimp only at hp
  have hp1 := mem_of_mem_dedup _ _ hp
  -- membership in the sorted list
  have hall : ∀ (l : List GTab.GSub) (x : GTab.GSub),
      x ∈ l.foldr (fun p acc => insertBy (fun a b => lexLt a.2 b.2) p acc) [] → x ∈ l := by
    intro l x hx
    induction l with
    | nil => simpa using hx
    | cons y t ih =>
      simp only [List.foldr_cons, mem_insertBy] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)
  have hp2 := hall _ _ hp1
  rcases List.mem_append.mp hp2 with h | h
  · exact hS p h
  · simp only [List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨q, hq, c, hc, hcq⟩ := h
    by_cases hqc : q.2.contains c = true
    · rw [if_pos hqc] at hcq; cases hcq
    · simp only [hqc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcq
      subst hcq
      refine ⟨?_, Or.inr rfl⟩
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact (hS q hq).1 g hg
      · simp at hg; rw [hg]; exact hreps c hc

theorem cyclicReps_lt (T : GTab) : ∀ c ∈ T.cyclicReps, c < T.size := by
  unfold GTab.cyclicReps
  have key : ∀ (l : List ℕ) (acc : List ℕ × List (List ℕ)), (∀ x ∈ acc.1, x < T.size) →
      (∀ x ∈ l, x < T.size) →
      ∀ x ∈ (l.foldl (fun (acc : List ℕ × List (List ℕ)) g =>
        let C := T.closure [g]
        if acc.2.contains C then acc else (acc.1 ++ [g], acc.2 ++ [C])) acc).1, x < T.size := by
    intro l
    induction l with
    | nil => intro acc h _; simpa using h
    | cons g t ih =>
      intro acc hacc hl
      simp only [List.foldl_cons]
      apply ih
      · split_ifs
        · exact hacc
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hacc x hx
          · simp at hx; rw [hx]; exact hl g List.mem_cons_self
      · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)
  exact key T.elems ([], []) (by simp) (by intro x hx; simpa [GTab.elems] using hx)

theorem subgroups_go_good (T : GTab) (reps : List ℕ) (hreps : ∀ c ∈ reps, c < T.size) :
    ∀ (f : ℕ) (S : List GTab.GSub), (∀ p ∈ S, T.GoodSub p) →
      ∀ p ∈ GTab.subgroups.go T reps f S, T.GoodSub p := by
  intro f
  induction f with
  | zero => intro S hS; simpa [GTab.subgroups.go] using hS
  | succ f ih =>
    intro S hS
    simp only [GTab.subgroups.go]
    split_ifs
    · exact hS
    · exact ih _ (joinStep_good T reps hreps S hS)

/-- **Every subgroup in `T.subgroups` is duplicate-free, inside `[0,size)`, and closed under the table
multiplication** (for the table of a group). -/
theorem subgroups_spec (T : GTab) (hT : T.IsGroupTab) :
    ∀ H ∈ T.subgroups, H.Nodup ∧ (∀ x ∈ H, x < T.size) ∧ (∀ x ∈ H, ∀ y ∈ H, T.mul x y ∈ H) := by
  intro H hH
  unfold GTab.subgroups at hH
  dsimp only at hH
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hH
  have hgood := subgroups_go_good T T.cyclicReps (cyclicReps_lt T) T.size [([], [T.one])]
    (by intro q hq; simp at hq; subst hq; exact ⟨by simp, Or.inl rfl⟩) p hp
  obtain ⟨hg, h | h⟩ := hgood
  · rw [h]
    refine ⟨List.nodup_singleton _, ?_, ?_⟩
    · intro x hx; simp at hx; subst hx; exact hT.one_lt
    · intro x hx y hy; simp at hx hy; subst hx; subst hy
      simpa using hT.one_mul _ hT.one_lt
  · rw [h]
    obtain ⟨hnd, -, hcl⟩ := closure_spec T hT p.1 hg
    refine ⟨hnd, ?_, hcl⟩
    -- elements of the closure are `< size`
    intro x hx
    have hnd' : (GTab.closure.go T p.1 T.size [T.one]).Nodup := hnd
    have := (closure_go_spec T hT p.1 hg T.size [T.one] (List.nodup_singleton _)
      (by intro x hx; simp at hx; subst hx; exact GTab.Reach.one) (by simp) (by simp)).2.2.1 x hx
    exact this.lt hT hg


/-! ## Symbols -/

theorem mem_msets {α : Type} : ∀ (L : List α) (r : ℕ) (β : List α), β ∈ msets L r → ∀ b ∈ β, b ∈ L := by
  intro L r
  induction r generalizing L with
  | zero => intro β h b hb; simp [msets] at h; subst h; simp at hb
  | succ r ih =>
    intro β h b hb
    simp only [msets, List.mem_flatMap] at h
    obtain ⟨t, ht, hβ⟩ := h
    have hsuf : ∀ x ∈ t, x ∈ L := fun x hx => ((List.mem_tails _ _).mp ht).subset hx
    cases t with
    | nil => simp at hβ
    | cons x t' =>
      simp only [List.mem_map] at hβ
      obtain ⟨β', hβ', rfl⟩ := hβ
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hsuf _ List.mem_cons_self
      · exact hsuf b (ih _ β' hβ' b hb')

theorem isHom_of_mem_chars (T : GTab) (D : ℕ) (H : List ℕ) {b : Chr} (h : b ∈ T.chars D H) :
    T.isHom D H b = true := by
  unfold GTab.chars at h
  dsimp only at h
  have := (mem_sortBy lexLt _ b).mp (mem_of_mem_dedupAdj _ _ h)
  exact (List.mem_filter.mp this).2

/-- What every symbol of `T.symbols n` satisfies: its `H` is an enumerated subgroup and every entry of
its `β` is a character (`isHom`) of `H`. -/
theorem symbol_spec (T : GTab) (n : ℕ) {s : Sym} (hs : s ∈ T.symbols n) :
    s.H ∈ T.subgroups ∧ ∀ b ∈ s.β, T.isHom T.exponent s.H b = true := by
  unfold GTab.symbols at hs
  simp only [List.mem_flatMap, List.mem_filter] at hs
  obtain ⟨H, ⟨hH, -⟩, hs⟩ := hs
  unfold GTab.symbolsOfH at hs
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at hs
  obtain ⟨r, -, β, ⟨hβ, -⟩, Y, -, rfl⟩ := hs
  refine ⟨hH, ?_⟩
  intro b hb
  have := mem_msets _ _ _ hβ b hb
  exact isHom_of_mem_chars T _ _ (List.mem_filter.mp this).1

theorem orderAux_pos (T : GTab) (x : ℕ) : ∀ (f cur k : ℕ), 0 < k → 0 < T.orderAux x f cur k := by
  intro f
  induction f with
  | zero => intro cur k hk; simpa [GTab.orderAux] using hk
  | succ f ih =>
    intro cur k hk
    simp only [GTab.orderAux]
    split_ifs
    · exact hk
    · exact ih _ _ (by omega)

theorem exponent_pos (T : GTab) : 0 < T.exponent := by
  unfold GTab.exponent
  have key : ∀ (l : List ℕ) (d : ℕ), 0 < d →
      0 < l.foldl (fun d i => Nat.lcm d (T.order i)) d := by
    intro l
    induction l with
    | nil => intro d hd; simpa using hd
    | cons i t ih =>
      intro d hd
      simp only [List.foldl_cons]
      apply ih
      exact Nat.lcm_pos hd (orderAux_pos T i _ _ _ (by norm_num))
  exact key _ 1 (by norm_num)

theorem restrict_eq_czero_iff (H : List ℕ) (δ b : Chr) :
    GTab.restrictChr H (kernelOf H δ) b = czero (kernelOf H δ) ↔
      ∀ x ∈ H, Chr.val H δ x = 0 → Chr.val H b x = 0 := by
  unfold GTab.restrictChr czero
  rw [List.map_inj_left]
  simp only [kernelOf, List.mem_filter, decide_eq_true_eq, and_imp]

/-- **T3 for symbols.** For a symbol `s` of the model of a group and two positions `i, j` of `β`:
"some `b_k ∈ ⟨δ⟩`" (the code's side condition, `δ = b_i − b_j`) iff "`β|_{ker δ}` has a zero entry"
(spec §1 / paper (4.2)). -/
theorem side_condition_iff {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ)
    {s : Sym} (hs : s ∈ E.tab.symbols n) (i j : Fin s.β.length) :
    (∃ b ∈ s.β, b ∈ charSpan E.tab.exponent s.H [s.diff E.tab.exponent i j]) ↔
      (∃ b ∈ s.β, GTab.restrictChr s.H (kernelOf s.H (s.diff E.tab.exponent i j)) b =
        czero (kernelOf s.H (s.diff E.tab.exponent i j))) := by
  have : NeZero E.tab.exponent := ⟨(exponent_pos E.tab).ne'⟩
  have hT := E.isGroupTab
  obtain ⟨hHmem, hβ⟩ := symbol_spec E.tab n hs
  obtain ⟨hnd, -, hcl⟩ := subgroups_spec E.tab hT _ hHmem
  have hZ : ∀ b ∈ s.β, ZHom E.tab E.tab.exponent s.H b := fun b hb => ZHom.of_isHom _ _ _ (hβ b hb)
  have hδ : ZHom E.tab E.tab.exponent s.H (s.diff E.tab.exponent i j) :=
    zhom_csub _ _ _ (hZ _ (List.get_mem _ _)) (hZ _ (List.get_mem _ _))
  constructor
  · rintro ⟨b, hb, hmem⟩
    exact ⟨b, hb, (restrict_eq_czero_iff _ _ _).mpr ((mem_charSpan_iff E.tab _ _ hnd hcl (hZ b hb) hδ).mp hmem)⟩
  · rintro ⟨b, hb, hmem⟩
    exact ⟨b, hb, (mem_charSpan_iff E.tab _ _ hnd hcl (hZ b hb) hδ).mpr ((restrict_eq_czero_iff _ _ _).mp hmem)⟩


namespace GTab

open Finsupp

/-- **REVIEW (B2, `b_i ≠ b_j`, `β|_{H̄}` has a zero entry):** the paper's wording of the side condition:
`H̄ = ker δ`, `δ = b_i − b_j`; if some `b_k|_{H̄} = 0` then `(H,Y,β) − (H,Y,β₁) − (H,Y,β₂)`. -/
def declB2aP (T : GTab) (n : ℕ) : Set FreeSym :=
  {r | ∃ s ∈ T.symbols n, ∃ i j : Fin s.β.length, i < j ∧ s.β.get i ≠ s.β.get j ∧
      (∃ b ∈ s.β, restrictChr s.H (kernelOf s.H (s.diff T.exponent i j)) b =
        czero (kernelOf s.H (s.diff T.exponent i j))) ∧
      r = single s 1 - single (s.setAt i (s.diff T.exponent i j)) 1
            - single (s.setAt j (s.diff T.exponent j i)) 1}

/-- **REVIEW (B2, `b_i ≠ b_j`, `β|_{H̄}` has no zero entry, the `Θ₂` term):** -/
def declB2bP (T : GTab) (n : ℕ) : Set FreeSym :=
  {r | ∃ s ∈ T.symbols n, ∃ i j : Fin s.β.length, i < j ∧ s.β.get i ≠ s.β.get j ∧
      ¬ (∃ b ∈ s.β, restrictChr s.H (kernelOf s.H (s.diff T.exponent i j)) b =
        czero (kernelOf s.H (s.diff T.exponent i j))) ∧
      r = single s 1 - single (s.setAt i (s.diff T.exponent i j)) 1
            - single (s.setAt j (s.diff T.exponent j i)) 1
            - single (s.restrict (kernelOf s.H (s.diff T.exponent i j))) 1}

/-- **REVIEW:** all declarative relations, with the paper's wording of the (B2) side condition. -/
def declRelsP (T : GTab) (n : ℕ) : Set FreeSym :=
  T.declC n ∪ T.declV n ∪ T.declB2eq n ∪ T.declB2aP n ∪ T.declB2bP n

end GTab

theorem declRelsP_eq {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ) :
    E.tab.declRelsP n = E.tab.declRels n := by
  have ha : E.tab.declB2aP n = E.tab.declB2a n := by
    ext r
    constructor
    · rintro ⟨s, hs, i, j, hij, hne, hc, hr⟩
      exact ⟨s, hs, i, j, hij, hne, (side_condition_iff E n hs i j).mpr hc, hr⟩
    · rintro ⟨s, hs, i, j, hij, hne, hc, hr⟩
      exact ⟨s, hs, i, j, hij, hne, (side_condition_iff E n hs i j).mp hc, hr⟩
  have hb : E.tab.declB2bP n = E.tab.declB2b n := by
    ext r
    constructor
    · rintro ⟨s, hs, i, j, hij, hne, hc, hr⟩
      exact ⟨s, hs, i, j, hij, hne, fun h => hc ((side_condition_iff E n hs i j).mp h), hr⟩
    · rintro ⟨s, hs, i, j, hij, hne, hc, hr⟩
      exact ⟨s, hs, i, j, hij, hne, fun h => hc ((side_condition_iff E n hs i j).mpr h), hr⟩
  unfold GTab.declRelsP GTab.declRels
  rw [ha, hb]

/-- **T3 (corollary).** `BC_n(G)` is `ℤ^{#symbols}` modulo (C), (V), (B2) with the side condition stated as in the
paper: `β|_{ker δ}` has a zero entry / no zero entry. -/
noncomputable def BCModel.equivDeclP (n : ℕ) {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) :
    BCModel n E ≃+ ((Fin (E.tab.symbols n).length → ℤ) ⧸
      (Submodule.span ℤ (E.tab.declRelsP n)).map (interp (E.tab.symbols n))) := by
  rw [declRelsP_eq]
  exact BCModel.equivDecl n E

end SNFCert.BC
