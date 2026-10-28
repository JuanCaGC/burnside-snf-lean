import SNFCert.Torsion

/-!
# The certificate checker

* `toMat` turns exported `List (List ℤ)` data into a `Matrix`; its spec is `toMat_apply`
  (entry `(i,j)` is `L[i][j]`).  This glue is **trusted**: it is part of what one reads to
  believe a concrete statement.
* `Certificate.check` is what the kernel evaluates (`decide +kernel`) on exported data.
* `Certificate.sound` : `check = true` ⟹ the group presented by `A` is read off `D`.
  Unimodularity is certified by integer right inverses `U * Uinv = 1`, `V * Vinv = 1`
  (Mathlib's `Matrix.det` is a Leibniz sum and cannot be evaluated beyond tiny sizes).
-/

open Matrix

namespace SNFCert

/-! ## Lists to matrices -/

/-- Matrix with entry `(i,j)` equal to `L[i][j]` (and `0` if out of range). -/
def toMat (m n : ℕ) (L : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (L.getD i []).getD j 0

/-- `L` has exactly `m` rows, each of length `n`. -/
def WF (m n : ℕ) (L : List (List ℤ)) : Bool :=
  L.length == m && L.all (fun r => r.length == n)

/-- **Spec of `toMat`**: entry `(i,j)` is `L[i][j]` whenever that entry exists. -/
theorem toMat_apply {m n : ℕ} {L : List (List ℤ)} (i : Fin m) (j : Fin n)
    (hi : i.val < L.length) (hj : j.val < (L[i.val]'hi).length) :
    toMat m n L i j = (L[i.val]'hi)[j.val]'hj := by
  simp [toMat, List.getD_eq_getElem?_getD, hi, hj]

/-- For well-formed data every entry exists, so `toMat_apply` always applies. -/
theorem WF.getElem {m n : ℕ} {L : List (List ℤ)} (h : WF m n L = true) (i : Fin m) (j : Fin n) :
    ∃ (hi : i.val < L.length), j.val < (L[i.val]'hi).length := by
  simp only [WF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hi : i.val < L.length := by rw [h1]; exact i.isLt
  have h3 : (L[i.val]'hi).length = n := h2 _ (List.getElem_mem hi)
  exact ⟨hi, by rw [h3]; exact j.isLt⟩

/-! ## Certificates -/

/-- Raw certificate as exported by Julia; `Uinv`, `Vinv` are the extra data that certify
unimodularity. -/
structure Certificate (m n : ℕ) where
  A : Matrix (Fin m) (Fin n) ℤ
  U : Matrix (Fin m) (Fin m) ℤ
  V : Matrix (Fin n) (Fin n) ℤ
  D : Matrix (Fin m) (Fin n) ℤ
  Uinv : Matrix (Fin m) (Fin m) ℤ
  Vinv : Matrix (Fin n) (Fin n) ℤ

/-- The minimal check: `U A V = D`, `U U⁻¹ = 1`, `V V⁻¹ = 1`, `D` diagonal. -/
def Certificate.check (c : Certificate m n) : Bool :=
  decide (c.U * c.A * c.V = c.D) && decide (c.U * c.Uinv = 1) && decide (c.V * c.Vinv = 1) &&
    decide (IsDiagRect c.D)

/-- Divisibility chain `d₀ ∣ d₁ ∣ … ∣ d_{n-1}` (this forces the zeros to come last). -/
def IsChain (d : Fin n → ℤ) : Prop := ∀ j k : Fin n, j.val + 1 = k.val → d j ∣ d k

instance (d : Fin n → ℤ) : Decidable (IsChain d) := by unfold IsChain; infer_instance

/-- Sanity test on top of `check`: `D` is in Smith form (divisibility chain). Not needed for
soundness of the group description. -/
def Certificate.checkSmith (c : Certificate m n) : Bool :=
  c.check && decide (IsChain (diagEntry c.D))

theorem Certificate.checkSmith_check {c : Certificate m n} (h : c.checkSmith = true) :
    c.check = true := by
  simp only [Certificate.checkSmith, Bool.and_eq_true] at h
  exact h.1

/-- `check = true` yields the hypotheses of Theorems 1 and 2. -/
theorem Certificate.check_spec {c : Certificate m n} (h : c.check = true) :
    IsUnit c.U.det ∧ IsUnit c.V.det ∧ c.U * c.A * c.V = c.D ∧ IsDiagRect c.D := by
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨Matrix.isUnit_det_of_right_inverse h2, Matrix.isUnit_det_of_right_inverse h3, h1, h4⟩

/-- **Soundness**: `check = true` ⟹ the group presented by `A` is `ℤ^freeRank × Π ℤ/|dᵢ|`. -/
noncomputable def Certificate.cokerEquiv (c : Certificate m n) (h : c.check = true) :
    Coker c.A ≃+ (Fin (freeRank (diagEntry c.D)) → ℤ) ×
      Π i : Fin (torsionInvariants (diagEntry c.D)).length,
        ZMod ((torsionInvariants (diagEntry c.D)).get i) :=
  let s := c.check_spec h
  cokerEquivFreeTorsion c.A c.U c.V c.D s.1 s.2.1 s.2.2.1 s.2.2.2

theorem Certificate.sound (c : Certificate m n) (h : c.check = true) :
    Nonempty (Coker c.A ≃+ (Fin (freeRank (diagEntry c.D)) → ℤ) ×
      Π i : Fin (torsionInvariants (diagEntry c.D)).length,
        ZMod ((torsionInvariants (diagEntry c.D)).get i)) :=
  ⟨c.cokerEquiv h⟩

end SNFCert
