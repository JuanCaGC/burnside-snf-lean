import SNFCert.Sparse.Defs

/-!
# Sparse integer matrices as row lists (Task C1): soundness

* `toMat_mulS`: `toMat m n (mulS X Y) = toMat m k X * toMat k n Y` when the columns of `X` are `< k`
  (implied by `WF m k X`).  No sortedness is needed for this: `addRow` preserves the meaning of
  rows whatever the fuel and whatever the order (see `val_addRowF`).
* `SparseCertificate.check : Bool` is what the kernel evaluates; `SparseCertificate.sound` reduces it to
  the *existing* `Certificate.check` / `Certificate.sound` (nothing there is changed).
-/

open Matrix

namespace SNFCert
namespace Sparse

/-! ## Rows -/

theorem SRow.val_nil (j : ℕ) : SRow.val [] j = 0 := by simp [SRow.val]

theorem SRow.val_cons (p : ℕ × ℤ) (r : SRow) (j : ℕ) :
    SRow.val (p :: r) j = (if p.1 = j then p.2 else 0) + SRow.val r j := by
  simp [SRow.val]

theorem SRow.val_append (r s : SRow) (j : ℕ) :
    SRow.val (r ++ s) j = SRow.val r j + SRow.val s j := by
  simp [SRow.val, List.sum_append]

theorem SRow.val_smulRow (x : ℤ) (r : SRow) (j : ℕ) :
    SRow.val (smulRow x r) j = x * SRow.val r j := by
  induction r with
  | nil => simp [smulRow, SRow.val]
  | cons p r ih =>
    simp only [smulRow] at ih ⊢
    rw [List.map_cons, SRow.val_cons, SRow.val_cons, ih]
    split_ifs <;> ring

/-- **Merge is meaning-preserving**, for every fuel and without any sortedness assumption. -/
theorem SRow.val_addRowF (f : ℕ) : ∀ (r s : SRow) (j : ℕ),
    SRow.val (addRowF f r s) j = SRow.val r j + SRow.val s j := by
  induction f with
  | zero => intro r s j; simp [addRowF, SRow.val_append]
  | succ f ih =>
    intro r s j
    match r, s with
    | [], s => simp [addRowF, SRow.val_nil]
    | (a, x) :: r, [] => simp [addRowF, SRow.val_nil]
    | (a, x) :: r, (b, y) :: s =>
      simp only [addRowF]
      split_ifs with h1 h2 h3
      · rw [SRow.val_cons, ih, SRow.val_cons, SRow.val_cons]; ring
      · rw [SRow.val_cons, ih, SRow.val_cons, SRow.val_cons]; ring
      · have hab : a = b := by omega
        subst hab
        rw [ih, SRow.val_cons, SRow.val_cons]
        split_ifs <;> simp_all <;> omega
      · have hab : a = b := by omega
        subst hab
        rw [SRow.val_cons, ih, SRow.val_cons, SRow.val_cons]
        split_ifs <;> simp_all <;> ring

theorem SRow.val_addRow (r s : SRow) (j : ℕ) :
    SRow.val (addRow r s) j = SRow.val r j + SRow.val s j :=
  SRow.val_addRowF _ r s j

theorem altSplit_getD {α : Type} (d : α) (xs : List α) (j : ℕ) :
    (altSplit xs).1.getD j d = xs.getD (2 * j) d ∧ (altSplit xs).2.getD j d = xs.getD (2 * j + 1) d := by
  induction xs generalizing j with
  | nil => simp [altSplit]
  | cons x r ih =>
    simp only [altSplit]
    constructor
    · cases j with
      | zero => simp
      | succ k =>
        rw [List.getD_cons_succ, (ih k).2]
        have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [this, List.getD_cons_succ]
    · rw [(ih j).1]
      have : 2 * j + 1 = 2 * j + 1 := rfl
      rw [List.getD_cons_succ]

theorem altSplit_length {α : Type} (xs : List α) :
    (altSplit xs).1.length + (altSplit xs).2.length = xs.length := by
  induction xs with
  | nil => simp [altSplit]
  | cons x r ih => simp only [altSplit, List.length_cons]; omega

theorem RowTree.get_ofListF (f : ℕ) : ∀ (Y : SparseMat), Y.length ≤ f → ∀ i,
    (RowTree.ofListF f Y).get i = Y.getD i [] := by
  induction f with
  | zero =>
    intro Y hY i
    have : Y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [RowTree.ofListF, RowTree.get]
  | succ f ih =>
    intro Y hY i
    cases Y with
    | nil => simp [RowTree.ofListF, RowTree.get]
    | cons x xs =>
      have hl := altSplit_length xs
      simp only [List.length_cons] at hY
      simp only [RowTree.ofListF, RowTree.get]
      split_ifs with h0 h1
      · subst h0; simp
      · rw [ih _ (by omega), (altSplit_getD [] xs _).1]
        obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
        have : 2 * (( 2 * k + 1) / 2) = 2 * k := by omega
        rw [this]
        have h2 : 2 * k + 1 = 2 * k + 1 := rfl
        rw [List.getD_cons_succ]
      · rw [ih _ (by omega), (altSplit_getD [] xs _).2]
        obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 2 := ⟨i / 2 - 1, by omega⟩
        have : 2 * ((2 * k + 2) / 2 - 1) + 1 = 2 * k + 1 := by omega
        rw [this]
        rw [List.getD_cons_succ]

theorem RowTree.get_ofList (Y : SparseMat) (l : ℕ) : (RowTree.ofList Y).get l = Y.getD l [] :=
  RowTree.get_ofListF _ Y le_rfl l

/-- Meaning of `vecMulS`: `∑ x * (row l of Y)` over the pairs `(l, x)`. -/
theorem SRow.val_vecMulS (Y : SparseMat) (r : SRow) (j : ℕ) :
    SRow.val (vecMulS (RowTree.ofList Y) r) j = (r.map fun p => p.2 * SRow.val (Y.getD p.1 []) j).sum := by
  induction r with
  | nil => simp [vecMulS, SRow.val_nil]
  | cons p r ih =>
    obtain ⟨l, x⟩ := p
    simp [vecMulS, SRow.val_addRow, SRow.val_smulRow, ih, RowTree.get_ofList]

/-- Regrouping a sum over the pairs of a row into a sum over the columns `< k`. -/
theorem sum_regroup (g : ℕ → ℤ) (k : ℕ) (r : SRow) (h : ∀ p ∈ r, p.1 < k) :
    (r.map fun p => p.2 * g p.1).sum = ∑ l : Fin k, SRow.val r l.val * g l.val := by
  induction r with
  | nil => simp [SRow.val_nil]
  | cons p r ih =>
    have hp : p.1 < k := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, ih', SRow.val_cons, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨p.1, hp⟩]
    · simp
    · intro b _ hb
      have : p.1 ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Matrices -/

theorem getD_map_nil (f : SRow → SRow) (hf : f [] = []) (X : SparseMat) (i : ℕ) :
    (X.map f).getD i [] = f (X.getD i []) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases X[i]? <;> simp [hf]

/-- **The product theorem**: the sparse product is the matrix product, provided the columns of `X`
are `< k` (this is what `WF m k X` gives). -/
theorem toMat_mulS {m k n : ℕ} (X Y : SparseMat) (hX : ∀ i, ∀ p ∈ X.getD i [], p.1 < k) :
    SparseMat.toMat m n (mulS X Y) = SparseMat.toMat m k X * SparseMat.toMat k n Y := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [SparseMat.toMat, Matrix.of_apply, mulS]
  rw [getD_map_nil _ rfl, SRow.val_vecMulS,
    sum_regroup (fun l => (Y.getD l []).val j.val) k _ (hX i.val)]

theorem SRow.wf_lt {n : ℕ} : ∀ {lo : ℕ} {r : SRow}, SRow.wf n lo r = true → ∀ p ∈ r, p.1 < n := by
  intro lo r
  induction r generalizing lo with
  | nil => simp
  | cons q r ih =>
    obtain ⟨j, v⟩ := q
    intro h p hp
    simp only [SRow.wf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, h2⟩, _⟩, h4⟩ := h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h2
    · exact ih h4 p hp

theorem SRow.wf_ge {n : ℕ} : ∀ {lo : ℕ} {r : SRow}, SRow.wf n lo r = true → ∀ p ∈ r, lo ≤ p.1 := by
  intro lo r
  induction r generalizing lo with
  | nil => simp
  | cons q r ih =>
    obtain ⟨j, v⟩ := q
    intro h p hp
    simp only [SRow.wf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, _⟩, _⟩, h4⟩ := h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h1
    · have := ih h4 p hp
      omega

theorem SRow.val_eq_zero_of_not_mem (r : SRow) (j : ℕ) (h : ∀ p ∈ r, p.1 ≠ j) : SRow.val r j = 0 := by
  induction r with
  | nil => exact SRow.val_nil j
  | cons p r ih =>
    rw [SRow.val_cons, if_neg (h p (by simp)), ih (fun q hq => h q (by simp [hq]))]
    simp

/-- In a well-formed row the stored value *is* the entry. -/
theorem SRow.val_of_mem {n : ℕ} : ∀ {lo : ℕ} {r : SRow}, SRow.wf n lo r = true →
    ∀ j v, (j, v) ∈ r → SRow.val r j = v := by
  intro lo r
  induction r generalizing lo with
  | nil => simp
  | cons q r ih =>
    obtain ⟨a, w⟩ := q
    intro h j v hmem
    have h' := h
    simp only [SRow.wf, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨_, _⟩, _⟩, h4⟩ := h'
    rcases List.mem_cons.1 hmem with heq | hmem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [SRow.val_cons, SRow.val_eq_zero_of_not_mem]
      · simp
      · intro p hp
        have := SRow.wf_ge h4 p hp
        omega
    · have hge : a + 1 ≤ j := SRow.wf_ge h4 _ hmem
      rw [SRow.val_cons, if_neg (show ¬ (a, w).1 = j by simp only; omega), ih h4 j v hmem]
      simp

theorem SparseMat.WF_length {m n : ℕ} {X : SparseMat} (h : SparseMat.WF m n X = true) : X.length = m := by
  simp only [SparseMat.WF, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem SparseMat.WF_row_wf {m n : ℕ} {X : SparseMat} (h : SparseMat.WF m n X = true) (i : ℕ) :
    SRow.wf n 0 (X.getD i []) = true := by
  simp only [SparseMat.WF, Bool.and_eq_true, List.all_eq_true] at h
  rw [List.getD_eq_getElem?_getD]
  cases hi : X[i]? with
  | none => simp [SRow.wf]
  | some r => exact h.2 r (List.mem_of_getElem? hi)

/-- Well-formed data has all columns in range. -/
theorem SparseMat.WF_col_lt {m n : ℕ} {X : SparseMat} (h : SparseMat.WF m n X = true) :
    ∀ i, ∀ p ∈ X.getD i [], p.1 < n :=
  fun i _ hp => SRow.wf_lt (SparseMat.WF_row_wf h i) _ hp

/-- Spec for well-formed data: a stored pair `(j, v)` in row `i` *is* the entry `(i, j)`. -/
theorem SparseMat.toMat_apply_of_mem {m n : ℕ} {X : SparseMat} (h : SparseMat.WF m n X = true)
    (i : Fin m) (j : Fin n) (v : ℤ) (hv : (j.val, v) ∈ X.getD i.val []) :
    SparseMat.toMat m n X i j = v :=
  SRow.val_of_mem (SparseMat.WF_row_wf h i.val) j.val v hv

/-- Spec: no pair at column `j` of row `i` means entry `0` (needs no `WF`). -/
theorem SparseMat.toMat_apply_of_not_mem {m n : ℕ} {X : SparseMat} (i : Fin m) (j : Fin n)
    (hv : ∀ p ∈ X.getD i.val [], p.1 ≠ j.val) : SparseMat.toMat m n X i j = 0 :=
  SRow.val_eq_zero_of_not_mem _ _ hv

/-! ## Identity and diagonal -/

theorem toMat_idS (m : ℕ) : SparseMat.toMat m m (idS m) = 1 := by
  ext i j
  have : (idS m).getD i.val [] = [(i.val, 1)] := by
    simp [idS, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
  simp only [SparseMat.toMat, Matrix.of_apply, this, SRow.val_cons, SRow.val_nil, add_zero]
  by_cases h : i = j
  · subst h; simp
  · have : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [this, Matrix.one_apply_ne h]

theorem diagFrom_getD (m : ℕ) : ∀ (i : ℕ) (d : List ℤ) (j : ℕ), j < m →
    (diagFrom m i d).getD j [] = if d.getD j 0 = 0 then [] else [(i + j, d.getD j 0)] := by
  induction m with
  | zero => intro i d j hj; omega
  | succ m ih =>
    intro i d j hj
    cases d with
    | nil =>
      cases j with
      | zero => simp [diagFrom]
      | succ k =>
        have := ih (i + 1) [] k (by omega)
        simp only [diagFrom, List.getD_cons_succ, this]
        simp
    | cons v d =>
      cases j with
      | zero => simp [diagFrom]
      | succ k =>
        have := ih (i + 1) d k (by omega)
        simp only [diagFrom, List.getD_cons_succ, this]
        have e : i + 1 + k = i + (k + 1) := by omega
        rw [e]

theorem isDiagRect_toMat_diagS (m n : ℕ) (d : List ℤ) :
    IsDiagRect (SparseMat.toMat m n (diagS m d)) := by
  intro i j
  by_cases h : i.val = j.val
  · exact Or.inl h
  · right
    have hrow := diagFrom_getD m 0 d i.val i.isLt
    apply SparseMat.toMat_apply_of_not_mem
    simp only [diagS, zero_add] at hrow ⊢
    rw [hrow]
    intro p hp
    split_ifs at hp with h0
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp; exact h

/-! ## The sparse certificate -/

/-- REVIEW: the data of a sparse certificate for an `m × n` integer matrix `A`.
`U (m×m)`, `V (n×n)` are unimodular with `U A V = D`, `D` diagonal with diagonal `d`;
`Uinv`, `Vinv` are right inverses (certify unimodularity); `T = U A` is an intermediate product
(so that the check is two products instead of a triple product).  All matrices are sparse row lists;
their meaning is `SparseMat.toMat`. -/
structure SparseCertificate (m n : ℕ) where
  A : SparseMat
  U : SparseMat
  V : SparseMat
  Uinv : SparseMat
  Vinv : SparseMat
  T : SparseMat
  d : List ℤ

namespace SparseCertificate

variable {m n : ℕ}

/-- `D` as a sparse matrix: the `m × n` diagonal matrix with diagonal `d`. -/
def D (c : SparseCertificate m n) : SparseMat := diagS m c.d

/-- Shapes and well-formedness of all data. -/
def checkShape (c : SparseCertificate m n) : Bool :=
  SparseMat.WF m n c.A && SparseMat.WF m m c.U && SparseMat.WF n n c.V &&
    SparseMat.WF m m c.Uinv && SparseMat.WF n n c.Vinv && SparseMat.WF m n c.T &&
    c.d.length == min m n

/-- `U * A = T`. -/
def checkUA (c : SparseCertificate m n) : Bool := decide (mulS c.U c.A = c.T)
/-- `T * V = D`. -/
def checkTV (c : SparseCertificate m n) : Bool := decide (mulS c.T c.V = c.D)
/-- `U * Uinv = 1`. -/
def checkUUinv (c : SparseCertificate m n) : Bool := decide (mulS c.U c.Uinv = idS m)
/-- `V * Vinv = 1`. -/
def checkVVinv (c : SparseCertificate m n) : Bool := decide (mulS c.V c.Vinv = idS n)

/-- What the kernel evaluates. -/
def check (c : SparseCertificate m n) : Bool :=
  c.checkShape && c.checkUA && c.checkTV && c.checkUUinv && c.checkVVinv

/-- The meaning of the sparse certificate, as the dense `Certificate` of `SNFCert/Checker.lean`. -/
def toCertificate (c : SparseCertificate m n) : Certificate m n where
  A := SparseMat.toMat m n c.A
  U := SparseMat.toMat m m c.U
  V := SparseMat.toMat n n c.V
  D := SparseMat.toMat m n c.D
  Uinv := SparseMat.toMat m m c.Uinv
  Vinv := SparseMat.toMat n n c.Vinv

/-- A successful sparse check yields a successful dense check of the meaning. -/
theorem check_toCertificate {c : SparseCertificate m n} (h : c.check = true) :
    c.toCertificate.check = true := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hs, hUA⟩, hTV⟩, hUU⟩, hVV⟩ := h
  simp only [checkShape, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨wA, wU⟩, wV⟩, wUi⟩, wVi⟩, wT⟩, _⟩ := hs
  simp only [checkUA, checkTV, checkUUinv, checkVVinv, decide_eq_true_eq] at hUA hTV hUU hVV
  have e1 : SparseMat.toMat m m c.U * SparseMat.toMat m n c.A = SparseMat.toMat m n c.T := by
    rw [← toMat_mulS (k := m) c.U c.A (SparseMat.WF_col_lt wU), hUA]
  have e2 : SparseMat.toMat m n c.T * SparseMat.toMat n n c.V = SparseMat.toMat m n c.D := by
    rw [← toMat_mulS (k := n) c.T c.V (SparseMat.WF_col_lt wT), hTV]
  have e3 : SparseMat.toMat m m c.U * SparseMat.toMat m m c.Uinv = 1 := by
    rw [← toMat_mulS (k := m) c.U c.Uinv (SparseMat.WF_col_lt wU), hUU, toMat_idS]
  have e4 : SparseMat.toMat n n c.V * SparseMat.toMat n n c.Vinv = 1 := by
    rw [← toMat_mulS (k := n) c.V c.Vinv (SparseMat.WF_col_lt wV), hVV, toMat_idS]
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, e3⟩, e4⟩, isDiagRect_toMat_diagS m n c.d⟩
  show SparseMat.toMat m m c.U * SparseMat.toMat m n c.A * SparseMat.toMat n n c.V = _
  rw [e1, e2]; rfl

/-- **Soundness of the sparse checker**: same statement as `Certificate.sound` for the matrices
`SparseMat.toMat … c.A` and `SparseMat.toMat … c.D`. -/
theorem sound (c : SparseCertificate m n) (h : c.check = true) :
    Nonempty (Coker (SparseMat.toMat m n c.A) ≃+
      (Fin (freeRank (diagEntry (SparseMat.toMat m n c.D))) → ℤ) ×
        Π i : Fin (torsionInvariants (diagEntry (SparseMat.toMat m n c.D))).length,
          ZMod ((torsionInvariants (diagEntry (SparseMat.toMat m n c.D))).get i)) :=
  Certificate.sound c.toCertificate (check_toCertificate h)

/-- Assembling `check = true` from its five conjuncts (so each can be a separate kernel evaluation). -/
theorem check_of_parts {c : SparseCertificate m n} (h1 : c.checkShape = true) (h2 : c.checkUA = true)
    (h3 : c.checkTV = true) (h4 : c.checkUUinv = true) (h5 : c.checkVVinv = true) :
    c.check = true := by
  simp [check, h1, h2, h3, h4, h5]

/-- Reading off the group when the free rank is `0` and the torsion invariants are the list `L`
(used for the concrete instances). -/
theorem sound_of_invariants (c : SparseCertificate m n) (h : c.check = true) (L : List ℕ)
    (hf : freeRank (diagEntry (SparseMat.toMat m n c.D)) = 0)
    (hL : torsionInvariants (diagEntry (SparseMat.toMat m n c.D)) = L) :
    Nonempty (Coker (SparseMat.toMat m n c.A) ≃+ Π i : Fin L.length, ZMod (L.get i)) := by
  obtain ⟨e⟩ := c.sound h
  have key : ∀ (f : ℕ) (T : List ℕ), f = 0 → T = L →
      Coker (SparseMat.toMat m n c.A) ≃+ ((Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) →
      Nonempty (Coker (SparseMat.toMat m n c.A) ≃+ Π i : Fin L.length, ZMod (L.get i)) := by
    intro f T hf hT e
    subst hf hT
    exact ⟨e.trans AddEquiv.uniqueProd⟩
  exact key _ _ hf hL e

end SparseCertificate

end Sparse
end SNFCert
