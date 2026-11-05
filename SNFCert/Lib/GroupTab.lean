import SNFCert.BC.Group
import SNFCert.Sparse.Soundness

/-!
# Library spike S3 (task L3): finite groups given by a Cayley table

A library user should be able to hand over **a multiplication table** instead of writing a Mathlib group and
proving by hand that its enumeration is complete.  This file provides

* `FinGroupTable`            : `size`, the rows of the Cayley table (`rows[i][j]` = index of `i * j`), the identity index;
* `FinGroupTable.IsGroupTab` : the group axioms on indices, as a `Prop` (closure, associativity, identity, inverses);
* `instance : Decidable T.IsGroupTab`, evaluated by `decide +kernel` through the `Bool` `FinGroupTable.check`;
* `FinGroupTable.Carrier T hT` : a type with a **genuine Mathlib `Group` instance** built from the table
  (`Group.ofLeftAxioms`; carrier = `Fin T.size`, wrapped in a structure so that no other `Mul` on `Fin` interferes);
* `FinGroupTable.enum T hT`  : a `GroupEnum (Carrier T hT)` whose completeness and absence of duplicates are proved
  **once, generically** (no `decide` per group);
* `FinGroupTable.enum_tab`   : the `GTab` computed by the existing model from `enum T hT` *is* `T.toGTab`, i.e. the
  table the user wrote.  So the relation matrix of `BCModel n (T.enum hT)` is computed from the user's table directly.

Nothing existing is changed (`GroupEnum`, `GTab`, `BCModel` are only *used*; decision D-L3).
Names live in `SNFCert.Lib` so that they do not clash with `SNFCert.BC.GTab.IsGroupTab` (the weaker, derived
property used by the C9 proofs).
-/

namespace SNFCert.Lib

open SNFCert.BC

/-- **REVIEW:** the data of a finite group given by its Cayley table.
* `size` = `k`, the elements are the indices `0, …, k-1`;
* `rows[i][j]` = the index of the product `i * j` (row = left factor, column = right factor);
* `one` = the index the user claims is the identity.
Nothing here is a group yet: `IsGroupTab` says that these data satisfy the group axioms. -/
structure FinGroupTable where
  size : ℕ
  rows : List (List ℕ)
  one : ℕ

/-! ## Fast random access (so that associativity costs `O(size³ log size)` rather than `O(size⁴)`)

Walking a list to its `l`-th element costs `l` kernel steps.  Rows are therefore put into a Braun tree (as in
`SNFCert.Sparse.RowTree`, but for lists of naturals): lookup costs `log₂` steps.  `NatTree.get_ofList` proves
that this is the same as `List.getD`. -/

/-- A binary tree of naturals used as an array with `O(log)` access. -/
inductive NatTree
  | leaf : NatTree
  | node : ℕ → NatTree → NatTree → NatTree

/-- Braun tree of a list (structural on the fuel; the fuel `l.length` is always enough). -/
def NatTree.ofListF : ℕ → List ℕ → NatTree
  | 0, _ => .leaf
  | _ + 1, [] => .leaf
  | f + 1, x :: xs =>
      .node x (NatTree.ofListF f (Sparse.altSplit xs).1) (NatTree.ofListF f (Sparse.altSplit xs).2)

/-- Braun tree of a list. -/
def NatTree.ofList (l : List ℕ) : NatTree := NatTree.ofListF l.length l

/-- Entry `i` (`0` if out of range). -/
def NatTree.get : NatTree → ℕ → ℕ
  | .leaf, _ => 0
  | .node v lt rt, i =>
      if i = 0 then v else if i % 2 = 1 then lt.get (i / 2) else rt.get (i / 2 - 1)

theorem NatTree.get_ofListF (f : ℕ) : ∀ (Y : List ℕ), Y.length ≤ f → ∀ i,
    (NatTree.ofListF f Y).get i = Y.getD i 0 := by
  induction f with
  | zero =>
    intro Y hY i
    have : Y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [NatTree.ofListF, NatTree.get]
  | succ f ih =>
    intro Y hY i
    cases Y with
    | nil => simp [NatTree.ofListF, NatTree.get]
    | cons x xs =>
      have hl := Sparse.altSplit_length xs
      simp only [List.length_cons] at hY
      simp only [NatTree.ofListF, NatTree.get]
      split_ifs with h0 h1
      · subst h0; simp
      · rw [ih _ (by omega), (Sparse.altSplit_getD 0 xs _).1]
        obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
        have : 2 * (( 2 * k + 1) / 2) = 2 * k := by omega
        rw [this]
        rw [List.getD_cons_succ]
      · rw [ih _ (by omega), (Sparse.altSplit_getD 0 xs _).2]
        obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 2 := ⟨i / 2 - 1, by omega⟩
        have : 2 * ((2 * k + 2) / 2 - 1) + 1 = 2 * k + 1 := by omega
        rw [this]
        rw [List.getD_cons_succ]

theorem NatTree.get_ofList (l : List ℕ) (i : ℕ) : (NatTree.ofList l).get i = l.getD i 0 :=
  NatTree.get_ofListF _ l le_rfl i

namespace FinGroupTable

/-- `i * j` on indices (`0` if out of range; out-of-range entries are excluded by `IsGroupTab`). -/
def mul (T : FinGroupTable) (i j : ℕ) : ℕ := (T.rows.getD i []).getD j 0

/-- The table in the format the BC model works with (`SNFCert.BC.GTab`). -/
def toGTab (T : FinGroupTable) : GTab := ⟨T.size, T.rows⟩

theorem toGTab_mul (T : FinGroupTable) (i j : ℕ) : T.toGTab.mul i j = T.mul i j := rfl

/-- **REVIEW:** `T` is the Cayley table of a group, stated on indices, line by line:
* `rows_length`, `row_length`, `entry_lt` : the table is a `size × size` array of indices `< size`
  (so the product of two elements is an element: closure);
* `one_lt`, `one_mul`, `mul_one`          : `one` is a two-sided identity;
* `inv`                                   : every `x` has a left inverse `y` (`y * x = one`);
* `assoc`                                 : `(a * b) * c = a * (b * c)` for all indices.
(Left inverses + left identity + associativity already make a group; the right-hand versions follow.) -/
structure IsGroupTab (T : FinGroupTable) : Prop where
  rows_length : T.rows.length = T.size
  row_length : ∀ r ∈ T.rows, r.length = T.size
  entry_lt : ∀ i j, i < T.size → j < T.size → T.mul i j < T.size
  one_lt : T.one < T.size
  one_mul : ∀ x, x < T.size → T.mul T.one x = x
  mul_one : ∀ x, x < T.size → T.mul x T.one = x
  inv : ∀ x, x < T.size → ∃ y, y < T.size ∧ T.mul y x = T.one
  assoc : ∀ a b c, a < T.size → b < T.size → c < T.size →
    T.mul (T.mul a b) c = T.mul a (T.mul b c)

/-! ### The decision procedure (what the kernel evaluates) -/

/-- Shape: `size` rows of length `size` with entries `< size`. -/
def checkShape (T : FinGroupTable) : Bool :=
  T.rows.length == T.size && T.rows.all fun r => r.length == T.size && r.all fun x => decide (x < T.size)

/-- `one` is a two-sided identity. -/
def checkOne (T : FinGroupTable) : Bool :=
  decide (T.one < T.size) &&
    (List.range T.size).all fun x => T.mul T.one x == x && T.mul x T.one == x

/-- Every element has a left inverse. -/
def checkInv (T : FinGroupTable) : Bool :=
  (List.range T.size).all fun x => (List.range T.size).any fun y => T.mul y x == T.one

/-- Associativity, for all `size³` triples, row by row: `(a*b)*c = a*(b*c)` for all `c` says that row `a*b`
is row `b` with every entry `y` replaced by the entry `y` of row `a` (looked up in a Braun tree of row `a`). -/
def checkAssoc (T : FinGroupTable) : Bool :=
  (List.range T.size).all fun a =>
    let ta := NatTree.ofList (T.rows.getD a [])
    (List.range T.size).all fun b => (T.rows.getD b []).map ta.get == T.rows.getD (T.mul a b) []

/-- All checks. -/
def check (T : FinGroupTable) : Bool := T.checkShape && T.checkOne && T.checkInv && T.checkAssoc

theorem checkShape_iff (T : FinGroupTable) : T.checkShape = true ↔
    T.rows.length = T.size ∧ ∀ r ∈ T.rows, r.length = T.size ∧ ∀ x ∈ r, x < T.size := by
  simp [checkShape, Bool.and_eq_true, List.all_eq_true]

theorem checkOne_iff (T : FinGroupTable) : T.checkOne = true ↔
    T.one < T.size ∧ ∀ x, x < T.size → T.mul T.one x = x ∧ T.mul x T.one = x := by
  simp [checkOne, Bool.and_eq_true, List.all_eq_true, List.mem_range]

theorem checkInv_iff (T : FinGroupTable) : T.checkInv = true ↔
    ∀ x, x < T.size → ∃ y, y < T.size ∧ T.mul y x = T.one := by
  simp [checkInv, List.all_eq_true, List.any_eq_true, List.mem_range]

theorem mul_eq_getElem (T : FinGroupTable) {i j : ℕ} (hi : i < T.rows.length)
    (hj : j < (T.rows[i]'hi).length) : T.mul i j = (T.rows[i]'hi)[j]'hj := by
  simp [mul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]

/-- Entries of a row of a well-shaped table are in range. -/
theorem entry_lt_of_shape {T : FinGroupTable} (h : T.rows.length = T.size ∧ ∀ r ∈ T.rows,
    r.length = T.size ∧ ∀ x ∈ r, x < T.size) (i j : ℕ) (hi : i < T.size) (hj : j < T.size) :
    T.mul i j < T.size := by
  obtain ⟨h1, h2⟩ := h
  have hi' : i < T.rows.length := by omega
  obtain ⟨h3, h4⟩ := h2 _ (List.getElem_mem hi')
  have hj' : j < (T.rows[i]'hi').length := by omega
  rw [mul_eq_getElem T hi' hj']
  exact h4 _ (List.getElem_mem hj')

/-- Shape of the table (the property `checkShape` decides). -/
def Shape (T : FinGroupTable) : Prop :=
  T.rows.length = T.size ∧ ∀ r ∈ T.rows, r.length = T.size ∧ ∀ x ∈ r, x < T.size

theorem getD_row_length {T : FinGroupTable} (hs : T.Shape) {i : ℕ} (hi : i < T.size) :
    (T.rows.getD i []).length = T.size := by
  have hi' : i < T.rows.length := by rw [hs.1]; exact hi
  rw [List.getD_eq_getElem _ _ hi']
  exact (hs.2 _ (List.getElem_mem hi')).1

theorem checkAssoc_iff (T : FinGroupTable) (hs : T.Shape) : T.checkAssoc = true ↔
    ∀ a b c, a < T.size → b < T.size → c < T.size →
      T.mul (T.mul a b) c = T.mul a (T.mul b c) := by
  have hlt := entry_lt_of_shape hs
  simp only [checkAssoc, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h a b c ha hb hc
    have h1 := h a ha b hb
    have hbc := hlt b c hb hc
    have hl : c < (T.rows.getD b []).length := by rw [getD_row_length hs hb]; exact hc
    have h2 := congrArg (fun l => l.getD c 0) h1
    -- LHS of `h2`: entry `c` of the mapped row; RHS: entry `c` of row `a*b`
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, ← List.getD_eq_getElem _ _ hl,
      NatTree.get_ofList] at h2
    exact h2.symm
  · intro h a ha b hb
    have hab := hlt a b ha hb
    apply List.ext_getElem
    · rw [List.length_map, getD_row_length hs hb, getD_row_length hs hab]
    · intro c h1 h2
      have hc : c < T.size := by rw [List.length_map, getD_row_length hs hb] at h1; exact h1
      have hl : c < (T.rows.getD b []).length := by rw [getD_row_length hs hb]; exact hc
      rw [List.getElem_map, NatTree.get_ofList]
      have e1 : (T.rows.getD b [])[c] = T.mul b c := by
        rw [← List.getD_eq_getElem _ 0 hl]; rfl
      have e2 : (T.rows.getD (T.mul a b) [])[c] = T.mul (T.mul a b) c := by
        rw [← List.getD_eq_getElem _ 0 h2]; rfl
      rw [e1, e2, h a b c ha hb hc]; rfl

/-- **`check` is correct and complete for `IsGroupTab`.** -/
theorem check_iff (T : FinGroupTable) : T.check = true ↔ T.IsGroupTab := by
  simp only [check, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hs, h1⟩, hi⟩, ha⟩
    have hs' := (checkShape_iff T).1 hs
    have h1' := (checkOne_iff T).1 h1
    have hi' := (checkInv_iff T).1 hi
    have ha' := (checkAssoc_iff T hs').1 ha
    exact ⟨hs'.1, fun r hr => (hs'.2 r hr).1, entry_lt_of_shape hs', h1'.1,
      fun x hx => (h1'.2 x hx).1, fun x hx => (h1'.2 x hx).2, hi', ha'⟩
  · intro h
    have hs : T.Shape := by
      refine ⟨h.rows_length, fun r hr => ⟨h.row_length r hr, fun x hx => ?_⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hi' : i < T.size := by have := h.rows_length; omega
      have hj' : j < T.size := by have := h.row_length _ (List.getElem_mem hi); omega
      have := h.entry_lt i j hi' hj'
      rwa [mul_eq_getElem T hi hj] at this
    exact ⟨⟨⟨(checkShape_iff T).2 hs,
      (checkOne_iff T).2 ⟨h.one_lt, fun x hx => ⟨h.one_mul x hx, h.mul_one x hx⟩⟩⟩,
      (checkInv_iff T).2 h.inv⟩, (checkAssoc_iff T hs).2 h.assoc⟩

/-- **REVIEW:** `IsGroupTab` is decidable; `decide +kernel` evaluates the `Bool` `check` (cost `O(size³)` table lookups). -/
instance (T : FinGroupTable) : Decidable T.IsGroupTab :=
  decidable_of_iff (T.check = true) (check_iff T)

/-! ## The Mathlib group of a table -/

/-- **REVIEW:** the elements of the group of a table that satisfies `IsGroupTab`: a wrapper around `Fin T.size`.
(`hT` is an argument of the *type* so that the `Group` instance below is found by unification with `hT`; the
wrapper keeps Mathlib's own `Mul`/`Group` instances on `Fin` out of the way.) -/
structure Carrier (T : FinGroupTable) (_hT : T.IsGroupTab) where
  idx : Fin T.size

variable {T : FinGroupTable} {hT : T.IsGroupTab}

@[ext] theorem Carrier.ext' {a b : Carrier T hT} (h : a.idx.val = b.idx.val) : a = b := by
  cases a; cases b; simp only [Carrier.mk.injEq]; exact Fin.ext h

instance : DecidableEq (Carrier T hT) := fun a b =>
  decidable_of_iff (a.idx = b.idx) ⟨fun h => Carrier.ext' (congrArg Fin.val h), fun h => h ▸ rfl⟩

instance : Mul (Carrier T hT) where
  mul a b := ⟨⟨T.mul a.idx b.idx, hT.entry_lt _ _ a.idx.isLt b.idx.isLt⟩⟩

instance : One (Carrier T hT) where
  one := ⟨⟨T.one, hT.one_lt⟩⟩

/-- Left inverse chosen with `Classical.choose` (never evaluated: the model only uses `*`). -/
noncomputable instance : Inv (Carrier T hT) where
  inv a := ⟨⟨Classical.choose (hT.inv a.idx a.idx.isLt),
    (Classical.choose_spec (hT.inv a.idx a.idx.isLt)).1⟩⟩

theorem Carrier.mul_val (a b : Carrier T hT) : (a * b).idx.val = T.mul a.idx b.idx := rfl
theorem Carrier.one_val : (1 : Carrier T hT).idx.val = T.one := rfl

/-- **REVIEW:** the group of a table.  Built with `Group.ofLeftAxioms` (associativity, left identity, left inverse),
each axiom being the corresponding field of `IsGroupTab`.  The multiplication of `Carrier T hT` is, by `rfl`,
`T.mul` on indices (`Carrier.mul_val`). -/
noncomputable instance instGroup : Group (Carrier T hT) :=
  Group.ofLeftAxioms
    (fun a b c => Carrier.ext' (hT.assoc _ _ _ a.idx.isLt b.idx.isLt c.idx.isLt))
    (fun a => Carrier.ext' (hT.one_mul _ a.idx.isLt))
    (fun a => Carrier.ext' (Classical.choose_spec (hT.inv a.idx a.idx.isLt)).2)

variable (T hT) in
/-- **REVIEW:** the enumeration of the elements of the table group by `0, 1, …, size-1`.  `nodup` and `complete` are
proved here once for every table: `List.finRange` has no duplicates and contains every `Fin`. -/
def enum : GroupEnum (Carrier T hT) where
  els := (List.finRange T.size).map Carrier.mk
  nodup := (List.nodup_finRange T.size).map fun a b h => by
    cases h; rfl
  complete := fun g => by
    exact List.mem_map.mpr ⟨g.idx, List.mem_finRange _, rfl⟩

variable (T hT) in
theorem enum_els_length : (enum T hT).els.length = T.size := by
  simp [enum]

variable (T hT) in
/-- **The table the model computes from `enum T hT` is the user's table.**  (So the kernel need not compute
`idxOf (a * b)`; it can compute `relationRows` from the literal `T.rows`.) -/
theorem enum_tab : (enum T hT).tab = T.toGTab := by
  have hlen : (enum T hT).els.length = T.size := enum_els_length T hT
  have hnd := (enum T hT).nodup
  -- the index of the element number `i` is `i`
  have hrows : ∀ i (hi : i < T.size), (enum T hT).els[i]'(by omega) = ⟨⟨i, hi⟩⟩ := by
    intro i hi
    simp [enum, List.getElem_finRange]
  unfold GroupEnum.tab toGTab
  simp only [hlen, GTab.mk.injEq, true_and]
  apply List.ext_getElem
  · simp [hlen, hT.rows_length]
  · intro i h1 h2
    have hi : i < T.size := by simpa [hlen] using h1
    have hrl : i < T.rows.length := by rw [hT.rows_length]; exact hi
    apply List.ext_getElem
    · simp [hlen, hT.row_length _ (List.getElem_mem hrl)]
    · intro j h3 h4
      have hj : j < T.size := by simpa [hlen] using h3
      have hjl : j < (T.rows[i]'hrl).length := by rw [hT.row_length _ (List.getElem_mem hrl)]; exact hj
      simp only [List.getElem_map]
      have e1 : (enum T hT).els[i]'(by omega) = ⟨⟨i, hi⟩⟩ := hrows i hi
      have e2 : (enum T hT).els[j]'(by omega) = ⟨⟨j, hj⟩⟩ := hrows j hj
      have hprod : (⟨⟨i, hi⟩⟩ : Carrier T hT) * ⟨⟨j, hj⟩⟩ =
          (enum T hT).els[T.mul i j]'(by have := hT.entry_lt i j hi hj; omega) := by
        rw [hrows _ (hT.entry_lt i j hi hj)]; rfl
      have hmul : T.mul i j = (T.rows[i]'hrl)[j]'hjl := by
        exact mul_eq_getElem T hrl hjl
      simp only [e1, e2, hprod]
      rw [hnd.idxOf_getElem]
      exact hmul

end FinGroupTable

end SNFCert.Lib
