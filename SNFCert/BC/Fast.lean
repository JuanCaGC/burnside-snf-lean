import SNFCert.BC.Stage
import SNFCert.PresentedLattice

/-!
# Fast kernel implementations of the bottlenecks of the model (task R9)

**Nothing in `Group.lean`, `Char.lean`, `Model.lean`, `Stage.lean` is changed.**  This file adds *new* definitions that
compute the same values with far fewer kernel reductions, each with a **proved** equality to the reference definition:

* `mulP`      : `T.mul i j` read from the whole multiplication table packed into ONE natural number
                (`packN`; kernel arithmetic on literals is GMP-accelerated), instead of two list walks;
* `closureB`  : the subgroup closure with a bitmask per round (`Nat.testBit`) instead of the cubic scan of `closure`;
* `ivP`       : `T.inv i` read from a packed inverse table (the reference `T.inv` is a search which recomputes `T.one`
                for every candidate);
* `relCF`     : (C) rows with `mulP` / `ivP`.

Every equality is conditional on a *decidable* hypothesis about the concrete table (`PackOK`, `InvOK`) that is checked in the
kernel by `decide +kernel` for the group at hand; the equalities themselves are proved for every `GTab`.
-/

namespace SNFCert.BC

open SNFCert

/-! ## Packing lists of small naturals into one natural number (base 256) -/

/-- Little-endian base-256 digits. -/
def packN (l : List ℕ) : ℕ := l.foldr (fun x a => x + 256 * a) 0

theorem packN_get : ∀ (l : List ℕ), (∀ x ∈ l, x < 256) → ∀ k : ℕ, packN l / 256 ^ k % 256 = l.getD k 0
  | [], _, k => by simp [packN]
  | x :: l, h, 0 => by
    have hx : x < 256 := h x (by simp)
    simp only [packN, List.foldr_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
    omega
  | x :: l, h, k + 1 => by
    have hx : x < 256 := h x (by simp)
    have ih := packN_get l (fun y hy => h y (by simp [hy])) k
    have e : packN (x :: l) / 256 ^ (k + 1) = packN l / 256 ^ k := by
      have h1 : packN (x :: l) = x + 256 * packN l := rfl
      have h2 : (x + 256 * packN l) / 256 = packN l := by omega
      rw [h1, pow_succ', ← Nat.div_div_eq_div_mul, h2]
    rw [e, ih]; simp

/-- Reading the flattened rows of a rectangular table. -/
theorem flatten_getD (sz : ℕ) : ∀ (rows : List (List ℕ)), (∀ r ∈ rows, r.length = sz) →
    ∀ i j : ℕ, i < rows.length → j < sz → rows.flatten.getD (i * sz + j) 0 = (rows.getD i []).getD j 0
  | [], _, i, j, hi, _ => by simp at hi
  | r :: rs, h, 0, j, _, hj => by
    have hr : r.length = sz := h r (by simp)
    simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  | r :: rs, h, i + 1, j, hi, hj => by
    have hr : r.length = sz := h r (by simp)
    have ih := flatten_getD sz rs (fun r' hr' => h r' (by simp [hr'])) i j (by simpa using hi) hj
    simp only [List.flatten_cons, List.getD_cons_succ]
    have : (i + 1) * sz + j = r.length + (i * sz + j) := by rw [hr]; ring
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD, ih]

/-! ## The packed multiplication table -/

/-- **Decidable side condition** for packing: the table is `size × size`, entries `< 256`, and `P` is its packing. -/
def PackOK (T : GTab) (P : ℕ) : Prop :=
  T.tab.length = T.size ∧ (∀ r ∈ T.tab, r.length = T.size) ∧ (∀ r ∈ T.tab, ∀ x ∈ r, x < 256) ∧
    P = packN T.tab.flatten

instance (T : GTab) (P : ℕ) : Decidable (PackOK T P) := by unfold PackOK; infer_instance

/-- `T.mul i j`, read from the packed table (the fallback branch is never evaluated for in-range arguments). -/
def mulP (T : GTab) (P : ℕ) (i j : ℕ) : ℕ :=
  if i < T.size ∧ j < T.size then P / 256 ^ (i * T.size + j) % 256 else T.mul i j

theorem mulP_eq {T : GTab} {P : ℕ} (h : PackOK T P) : mulP T P = T.mul := by
  obtain ⟨hl, hr, hx, hP⟩ := h
  funext i j
  unfold mulP
  split_ifs with hij
  · obtain ⟨hi, hj⟩ := hij
    have hxf : ∀ x ∈ T.tab.flatten, x < 256 := by
      intro x hxm
      obtain ⟨r, hrm, hxr⟩ := List.mem_flatten.mp hxm
      exact hx r hrm x hxr
    rw [hP, packN_get _ hxf, flatten_getD T.size T.tab hr i j (by omega) hj]
    rfl
  · rfl

/-! ## Subgroup closure with a bitmask per round -/

theorem beq_nat_decide (a b : ℕ) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

theorem testBit_foldl_or {α : Type} (f : α → ℕ) (L : List α) (b y : ℕ) :
    (L.foldl (fun b x => b ||| (1 <<< f x)) b).testBit y = (b.testBit y || L.any fun x => f x == y) := by
  induction L generalizing b with
  | nil => simp
  | cons x L ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [List.any_cons]
    cases b.testBit y <;> cases L.any (fun x => f x == y) <;> simp [beq_nat_decide]

/-- Subgroup closure (same fixpoint iteration as `GTab.closure`), with the set of reached elements kept as a bitmask. -/
def closureB (m : ℕ → ℕ → ℕ) (size one : ℕ) (gens : List ℕ) : List ℕ := go size [one]
where
  go : ℕ → List ℕ → List ℕ
    | 0, S => S
    | f + 1, S =>
      let bits := S.foldl (fun b x => gens.foldl (fun b g => b ||| (1 <<< m x g)) (b ||| (1 <<< x))) 0
      let S' := (List.range size).filter fun y => bits.testBit y
      if S'.length == S.length then S else go f S'

theorem testBit_bits (m : ℕ → ℕ → ℕ) (gens S : List ℕ) (b y : ℕ) :
    (S.foldl (fun b x => gens.foldl (fun b g => b ||| (1 <<< m x g)) (b ||| (1 <<< x))) b).testBit y =
      (b.testBit y || S.any fun x => x == y || gens.any fun g => m x g == y) := by
  induction S generalizing b with
  | nil => simp
  | cons x S ih =>
    rw [List.foldl_cons, ih, testBit_foldl_or (fun g => m x g), Nat.testBit_or, Nat.one_shiftLeft,
      Nat.testBit_two_pow]
    simp only [List.any_cons]
    cases b.testBit y <;> cases S.any (fun x => x == y || gens.any fun g => m x g == y) <;>
      cases gens.any (fun g => m x g == y) <;> simp [beq_nat_decide]

theorem closureB_go_eq (T : GTab) (gens : List ℕ) :
    ∀ (f : ℕ) (S : List ℕ), closureB.go T.mul T.size gens f S = GTab.closure.go T gens f S
  | 0, S => rfl
  | f + 1, S => by
    have hp : ((List.range T.size).filter fun y =>
        (S.foldl (fun b x => gens.foldl (fun b g => b ||| (1 <<< T.mul x g)) (b ||| (1 <<< x))) 0).testBit y) =
        T.elems.filter fun y => S.contains y || S.any fun x => gens.any fun g => T.mul x g == y := by
      apply List.filter_congr
      intro y _
      rw [testBit_bits]
      simp only [Nat.zero_testBit, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp [List.any_eq_true]
      constructor
      · rintro ⟨x, hx, h | ⟨g, hg, h⟩⟩
        · exact Or.inl (h ▸ hx)
        · exact Or.inr ⟨x, hx, g, hg, h⟩
      · rintro (h | ⟨x, hx, g, hg, h⟩)
        · exact ⟨y, h, Or.inl rfl⟩
        · exact ⟨x, hx, Or.inr ⟨g, hg, h⟩⟩
    simp only [closureB.go, GTab.closure.go]
    rw [hp, closureB_go_eq T gens f]

/-- **`closureB` is `GTab.closure`.** -/
theorem closureB_eq (T : GTab) (m : ℕ → ℕ → ℕ) (one : ℕ) (hm : m = T.mul) (ho : one = T.one) (gens : List ℕ) :
    closureB m T.size one gens = T.closure gens := by
  subst hm ho
  exact closureB_go_eq T gens T.size [T.one]

/-- `GTab.newOf` with the bitmask closure and the packed table (`one` is passed as a literal). -/
def GTab.newOfB (T : GTab) (P one : ℕ) (reps : List ℕ) (p : GTab.GSub) : List GTab.GSub :=
  reps.filterMap fun c =>
    if p.2.contains c then none else some (p.1 ++ [c], closureB (mulP T P) T.size one (p.1 ++ [c]))

/-- **`newOfB` is `newOf`** (given the packing hypothesis and `one = T.one`). -/
theorem GTab.newOfB_eq {T : GTab} {P one : ℕ} (hP : PackOK T P) (ho : one = T.one) (reps : List ℕ)
    (p : GTab.GSub) : T.newOfB P one reps p = T.newOf reps p := by
  unfold GTab.newOfB GTab.newOf
  congr 1; funext c
  simp only [closureB_eq T (mulP T P) one (mulP_eq hP) ho]

/-! ## The inverse table -/

/-- Decidable side condition: `Pi` packs the list of inverses. -/
def InvOK (T : GTab) (Pi : ℕ) : Prop := (∀ i ∈ T.elems, T.inv i < 256) ∧ Pi = packN (T.elems.map T.inv)

instance (T : GTab) (Pi : ℕ) : Decidable (InvOK T Pi) := by unfold InvOK; infer_instance

/-- `T.inv i` from the packed inverse table. -/
def ivP (T : GTab) (Pi : ℕ) (i : ℕ) : ℕ := if i < T.size then Pi / 256 ^ i % 256 else T.inv i

theorem ivP_eq {T : GTab} {Pi : ℕ} (h : InvOK T Pi) : ivP T Pi = T.inv := by
  obtain ⟨h1, h2⟩ := h
  funext i
  unfold ivP
  split_ifs with hi
  · have hx : ∀ x ∈ T.elems.map T.inv, x < 256 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact h1 j hj
    rw [h2, packN_get _ hx]
    have hi' : i < (List.range T.size).length := by simpa using hi
    simp [GTab.elems, List.getD_eq_getElem?_getD, List.getElem?_map, hi]
  · rfl

/-! ## (C) rows with abstract multiplication / inverse -/

/-- `g x g⁻¹` for an abstract multiplication `m` and inverse `iv`. -/
def conjM (m : ℕ → ℕ → ℕ) (iv : ℕ → ℕ) (g x : ℕ) : ℕ := m (m g x) (iv g)

/-- `GTab.conjSub` with abstract `m`, `iv`. -/
def conjSubM (m : ℕ → ℕ → ℕ) (iv : ℕ → ℕ) (g : ℕ) (H : List ℕ) : List ℕ := sortNat (H.map (conjM m iv g))

/-- `GTab.conjChr` with abstract `m`, `iv`. -/
def conjChrM (m : ℕ → ℕ → ℕ) (iv : ℕ → ℕ) (g : ℕ) (H : List ℕ) (b : Chr) : Chr :=
  (conjSubM m iv g H).map fun h' => Chr.val H b (conjM m iv (iv g) h')

/-- `GTab.relC` with abstract `m`, `iv`, `size`. -/
def relCM (m : ℕ → ℕ → ℕ) (iv : ℕ → ℕ) (size : ℕ) (syms : List Sym) (s : Sym) : List SparseRow :=
  (List.range size).map fun g =>
    let s' : Sym := { H := conjSubM m iv g s.H, Y := conjSubM m iv g s.Y,
                      β := sortBy lexLt (s.β.map (conjChrM m iv g s.H)) }
    [(GTab.colOf syms s, 1), (GTab.colOf syms s', -1)]

theorem relC_eq_relCM (T : GTab) (syms : List Sym) (s : Sym) :
    T.relC syms s = relCM T.mul T.inv T.size syms s := rfl

/-- The relations contributed by one symbol, with the packed tables. -/
def chunkF (T : GTab) (P Pi D : ℕ) (syms : List Sym) (s : Sym) : List SparseRow :=
  relCM (mulP T P) (ivP T Pi) T.size syms s ++ GTab.relV D syms s ++ GTab.relB2 D syms s

theorem chunkF_eq {T : GTab} {P Pi : ℕ} (hP : PackOK T P) (hI : InvOK T Pi) (D : ℕ) (syms : List Sym)
    (s : Sym) : chunkF T P Pi D syms s = GTab.chunk T D syms s := by
  unfold chunkF GTab.chunk
  rw [mulP_eq hP, ivP_eq hI, relC_eq_relCM]

/-! ## Row sets: checking `dropTrivialRows` without the quadratic scan

`dropTrivialRows` keeps the first occurrence of every non-empty normalised row.  What the presented group needs is only the
*set* of these rows (`rowLattice_dropTrivialRows`, `mem_dropTrivialRows`).  The generator (untrusted) supplies, per group of
chunks, a boolean *mask* that selects a sub-list `out` of the normalised rows, and for every normalised row a *pointer* to
its position in the final list `rowsL`; the kernel checks both with `selMask` / `coverPtr` (cost: linear in the number of rows
times the pointer length, no row comparison against the whole accumulator). -/

/-- Normalised, non-empty rows (the list that `dropTrivialRows` folds over). -/
def normNE (rows : List SparseRow) : List SparseRow := (rows.map SparseRow.normalize).filter fun r => !r.isEmpty

/-- The sub-list selected by a mask. -/
def selMask : List SparseRow → List Bool → List SparseRow
  | r :: rs, b :: bs => if b then r :: selMask rs bs else selMask rs bs
  | _, _ => []

theorem mem_of_selMask : ∀ {rs : List SparseRow} {bs : List Bool} {x : SparseRow}, x ∈ selMask rs bs → x ∈ rs
  | r :: rs, b :: bs, x, h => by
    simp only [selMask] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_selMask h)
    · exact List.mem_cons_of_mem _ (mem_of_selMask h)
  | [], _, x, h => by simp [selMask] at h
  | _ :: _, [], x, h => by simp [selMask] at h

/-- Every row of the first list is non-empty and equals the row of `R` at the corresponding pointer. -/
def coverPtr (R : List SparseRow) : List SparseRow → List ℕ → Bool
  | [], [] => true
  | r :: rs, p :: ps => !r.isEmpty && (R.getD p [] == r) && coverPtr R rs ps
  | _, _ => false

theorem coverPtr_sound {R : List SparseRow} :
    ∀ {rs : List SparseRow} {ps : List ℕ}, coverPtr R rs ps = true → ∀ r ∈ rs, r ∈ R
  | [], [], _, r, hr => by simp at hr
  | r :: rs, p :: ps, h, x, hx => by
    simp only [coverPtr, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hne, heq⟩, hrest⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · have heq' : R.getD p [] = x := by simpa using heq
      by_cases hp : p < R.length
      · rw [← heq']
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
        exact List.getElem_mem hp
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at heq'
        simp at heq'
        subst heq'
        simp at hne
    · exact coverPtr_sound hrest x hx
  | [], _ :: _, h, _, _ => by simp [coverPtr] at h
  | _ :: _, [], h, _, _ => by simp [coverPtr] at h

/-- One group of chunks: the selection `out` of its normalised rows, and the cover of all its normalised rows by `rowsL`. -/
def GroupOK (rowsL : List SparseRow) (grp : List (List SparseRow)) (out : List SparseRow) (mask : List Bool)
    (ptr : List ℕ) : Bool :=
  (selMask (normNE grp.flatten) mask == out) && coverPtr rowsL (normNE grp.flatten) ptr

theorem GroupOK_sound {rowsL grp out mask ptr} (h : GroupOK rowsL grp out mask ptr = true) :
    (∀ x ∈ out, x ∈ normNE grp.flatten) ∧ (∀ x ∈ normNE grp.flatten, x ∈ rowsL) := by
  simp only [GroupOK, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨fun x hx => ?_, coverPtr_sound h.2⟩
  rw [← h.1] at hx
  exact mem_of_selMask hx

/-- All groups. -/
def GroupsOK (rowsL : List SparseRow) :
    List (List (List SparseRow)) → List (List SparseRow) → List (List Bool) → List (List ℕ) → Bool
  | g :: gs, o :: os, m :: ms, p :: ps => GroupOK rowsL g o m p && GroupsOK rowsL gs os ms ps
  | [], [], [], [] => true
  | _, _, _, _ => false

theorem GroupsOK_nil (rowsL : List SparseRow) : GroupsOK rowsL [] [] [] [] = true := rfl

theorem GroupsOK_cons {rowsL g o m p gs os ms ps} (h1 : GroupOK rowsL g o m p = true)
    (h2 : GroupsOK rowsL gs os ms ps = true) : GroupsOK rowsL (g :: gs) (o :: os) (m :: ms) (p :: ps) = true := by
  simp [GroupsOK, h1, h2]

theorem normNE_append (a b : List SparseRow) : normNE (a ++ b) = normNE a ++ normNE b := by
  simp [normNE, List.map_append, List.filter_append]

theorem GroupsOK_sound {rowsL : List SparseRow} :
    ∀ {gs os ms ps}, GroupsOK rowsL gs os ms ps = true →
      (∀ x ∈ os.flatten, x ∈ normNE (gs.flatten.flatten)) ∧ (∀ x ∈ normNE (gs.flatten.flatten), x ∈ rowsL)
  | [], [], [], [], _ => by simp [normNE]
  | g :: gs, o :: os, m :: ms, p :: ps, h => by
    simp only [GroupsOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨a1, a2⟩ := GroupOK_sound h1
    obtain ⟨b1, b2⟩ := GroupsOK_sound h2
    simp only [List.flatten_cons, List.flatten_append, normNE_append, List.mem_append]
    constructor
    · rintro x (hx | hx)
      · exact Or.inl (a1 x hx)
      · exact Or.inr (b1 x hx)
    · rintro x (hx | hx)
      · exact a2 x hx
      · exact b2 x hx
  | [], _ :: _, _, _, h => by simp [GroupsOK] at h
  | _ :: _, [], _, _, h => by simp [GroupsOK] at h
  | _ :: _, _ :: _, [], _, h => by simp [GroupsOK] at h
  | _ :: _, _ :: _, _ :: _, [], h => by simp [GroupsOK] at h
  | [], [], _ :: _, _, h => by simp [GroupsOK] at h
  | [], [], [], _ :: _, h => by simp [GroupsOK] at h

/-- Membership in `normNE rows` is membership in `dropTrivialRows rows`. -/
theorem mem_normNE_iff (rows : List SparseRow) (x : SparseRow) :
    x ∈ normNE rows ↔ x ∈ dropTrivialRows rows := by
  rw [mem_dropTrivialRows]
  simp only [normNE, List.mem_filter, List.mem_map, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hne⟩; exact ⟨r, hr, rfl, hne⟩
  · rintro ⟨r, hr, rfl, hne⟩; exact ⟨⟨r, hr, rfl⟩, hne⟩

/-- **Stage lemma.**  The generator's final list `rowsL` has exactly the members of `dropTrivialRows` of the chunk rows. -/
theorem mem_rowsL_iff {chunksL : List (List SparseRow)} {gs : List (List (List SparseRow))}
    {os : List (List SparseRow)} {ms : List (List Bool)} {ps : List (List ℕ)} {rowsL : List SparseRow}
    (hsplit : chunksL = gs.flatten) (hrows : rowsL = os.flatten) (hok : GroupsOK rowsL gs os ms ps = true)
    (x : SparseRow) : x ∈ rowsL ↔ x ∈ dropTrivialRows chunksL.flatten := by
  obtain ⟨h1, h2⟩ := GroupsOK_sound hok
  rw [← mem_normNE_iff, hsplit]
  constructor
  · intro hx; exact h1 x (hrows ▸ hx)
  · intro hx; exact h2 x hx

/-- **Glue for the whole stage**: the staged `symbols`, `exponent`, chunks and covers give the members of `relationRows`. -/
theorem mem_relationRows_stage {T : GTab} {n D : ℕ} {syms : List Sym} {cs : List (List SparseRow)}
    {gs : List (List (List SparseRow))} {os : List (List SparseRow)} {ms : List (List Bool)} {ps : List (List ℕ)}
    {rowsL : List SparseRow} (hs : T.symbols n = syms) (hD : T.exponent = D)
    (hc : List.Forall₂ (fun s c => GTab.chunk T D syms s = c) syms cs)
    (hsplit : cs = gs.flatten) (hrows : rowsL = os.flatten) (hok : GroupsOK rowsL gs os ms ps = true) :
    ∀ x, x ∈ rowsL ↔ x ∈ T.relationRows n := by
  intro x
  rw [GTab.relationRows_eq, hs, hD, GTab.flatMap_stage _ _ _ hc]
  exact mem_rowsL_iff hsplit hrows hok x

/-- Two row lists with the same members present isomorphic groups. -/
def PresentedGroup.equivOfMemIff (n : ℕ) {l l' : List SparseRow} (h : ∀ r, r ∈ l ↔ r ∈ l') :
    PresentedGroup l.length n l ≃+ PresentedGroup l'.length n l' :=
  (Submodule.quotEquivOfEq _ _
    ((rowSpan_relMatrix n l).trans ((rowLattice_congr h).trans (rowSpan_relMatrix n l').symm))).toAddEquiv

/-- **From the staged row list to `BCModel`.**  If `rowsL` has the same members as `relationRows` and `N` is the number of symbols,
then `BCModel n E ≃+ T` follows from `PresentedGroup rowsL.length N rowsL ≃+ T` (the group presented by the staged list). -/
theorem BCModel.nonempty_equiv_of_mem_iff (n : ℕ) {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G)
    {rowsL : List SparseRow} {N : ℕ} (hN : (E.tab.symbols n).length = N)
    (h : ∀ x, x ∈ rowsL ↔ x ∈ E.tab.relationRows n) (T : Type) [AddCommGroup T]
    (e : Nonempty (PresentedGroup rowsL.length N rowsL ≃+ T)) : Nonempty (BCModel n E ≃+ T) := by
  subst hN
  obtain ⟨e⟩ := e
  exact ⟨(PresentedGroup.equivOfMemIff _ (fun r => (h r).symm)).trans e⟩

/-! ## Staging the table of a Mathlib group row by row -/

/-- **`E.tab = T` row by row.**  The hypothesis `h` is one small kernel computation per row (`E.els.getD i 1` is the `i`-th
element); this keeps the kernel's working set to a single row (the one-piece evaluation of `GroupEnum.tab` for `A₅` needs 9 GB). -/
theorem GroupEnum.tab_stage {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) {T : GTab}
    (hs : E.els.length = T.size) (hl : T.tab.length = T.size)
    (h : ∀ i ∈ List.range T.size, E.els.map (fun b => E.els.idxOf (E.els.getD i 1 * b)) = T.tab.getD i []) :
    E.tab = T := by
  apply GTab.ext' hs
  show E.els.map (fun a => E.els.map fun b => E.els.idxOf (a * b)) = T.tab
  apply List.ext_getElem
  · simp [hs, hl]
  · intro i h1 h2
    have hi : i < E.els.length := by simpa using h1
    rw [List.getElem_map]
    have := h i (List.mem_range.mpr (hs ▸ hi))
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)] at this
    exact this

/-! ## Staging the sorting step of `joinStep`

`joinFinish l` inserts the elements of `l` one by one (from the right) into a sorted list: quadratic.  We cut `l` into consecutive
pieces and check each piece's insertion into the previous accumulator as a separate small theorem (`insAll`). -/

/-- Insert all elements of `l` into the sorted accumulator `acc` (the fold of `joinStep`, from a given start). -/
def insAll (l : List GTab.GSub) (acc : List GTab.GSub) : List GTab.GSub :=
  l.foldr (fun p acc => insertBy (fun a b => lexLt a.2 b.2) p acc) acc

theorem joinFinish_eq_insAll (l : List GTab.GSub) :
    GTab.joinFinish l = GTab.joinStep.dedup (insAll l []) := rfl

theorem insAll_append (a b acc : List GTab.GSub) : insAll (a ++ b) acc = insAll a (insAll b acc) := by
  simp [insAll, List.foldr_append]

end SNFCert.BC
