import Mathlib
import SNFCert.Spike.Data

/-!
# DRAFT of the Phase 1 statements — for review.  Every `sorry` here is a STUB.

Nothing in this file is proved.  It is deliberately NOT imported by `SNFCert.lean`, so
`lake build` is not affected; check it with `lake env lean SNFCert/Statement.lean`
(expected: only "declaration uses sorry" warnings).

Conventions
* `A : Matrix (Fin m) (Fin n) ℤ`; the **rows** of `A` are the relations among `n` generators.
* The group is `Coker A = ℤⁿ / rowSpan A`, `rowSpan A = range (x ↦ x ᵥ* A)`.
  (In the Julia code this is `coker(Aᵀ)`; there is no transposition in the Lean statement.)
* Certificate: `U * A * V = D`, `U` (m×m) and `V` (n×n) unimodular, `D` (m×n) diagonal.
-/

open Matrix

namespace SNFCert

variable {m n : ℕ}

/-! ## Definitions -/

/-- Row span of `A` inside `ℤⁿ`. -/
abbrev rowSpan (A : Matrix (Fin m) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.range A.vecMulLinear

/-- The group presented by `A`: `n` generators, one relation per row. -/
abbrev Coker (A : Matrix (Fin m) (Fin n) ℤ) : Type := (Fin n → ℤ) ⧸ rowSpan A

/-- `D` is "diagonal" (rectangular): every entry off the main diagonal vanishes
(written `i = j ∨ D i j = 0` so that it is decidable; `D` is typed as a plain function,
which is what `Matrix` unfolds to, because instance search fails on the `Matrix` wrapper). -/
def IsDiagRect (D : Fin m → Fin n → ℤ) : Prop := ∀ i j, i.val = j.val ∨ D i j = 0

instance (D : Fin m → Fin n → ℤ) : Decidable (IsDiagRect D) := by
  unfold IsDiagRect; infer_instance

instance (D : Matrix (Fin m) (Fin n) ℤ) : Decidable (IsDiagRect D) :=
  inferInstanceAs (Decidable (IsDiagRect (m := m) (n := n) (fun i j => D i j)))

/-- The `n` diagonal entries of `D`, padded with `0` when `n > m` (those generators are free). -/
def diagEntry (D : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) : ℤ :=
  if h : j.val < m then D ⟨j.val, h⟩ j else 0

/-- Divisibility chain `d₀ ∣ d₁ ∣ … ∣ d_{n-1}` (this forces the zeros to come last). -/
def IsChain (d : Fin n → ℤ) : Prop := ∀ j k : Fin n, j.val + 1 = k.val → d j ∣ d k

instance (d : Fin n → ℤ) : Decidable (IsChain d) := by unfold IsChain; infer_instance

/-- Number of zero diagonal entries = number of free `ℤ` summands (`= n - rank A`). -/
def freeRank (d : Fin n → ℤ) : ℕ := (List.ofFn d).count 0

/-- The `|dᵢ| > 1` (the `|dᵢ| = 1` contribute the trivial group `ℤ/1`). -/
def torsionInvariants (d : Fin n → ℤ) : List ℕ :=
  ((List.ofFn d).map Int.natAbs).filter (1 < ·)

/-! ## Theorem 1 (the mathematical core) -/

/-- If `U A V = D` with `U`, `V` unimodular and `D` diagonal, then
`ℤⁿ / rowspan A ≃ Π_j ℤ/|d_j|` (with `ZMod 0 = ℤ`, so zero entries are the free part).
NB: the divisibility chain is *not* needed for this isomorphism. -/
theorem coker_equiv_pi_zmod (A : Matrix (Fin m) (Fin n) ℤ)
    (U : Matrix (Fin m) (Fin m) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin m) (Fin n) ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hUAV : U * A * V = D) (hD : IsDiagRect D) :
    Nonempty (Coker A ≃+ Π j : Fin n, ZMod (diagEntry D j).natAbs) := by
  sorry

/-! ## Theorem 2 (the form asked for in the project: free part × torsion) -/

/-- Same hypotheses: `ℤⁿ / rowspan A ≃ ℤ^(#zeros) × Π_{|dᵢ|>1} ℤ/|dᵢ|`. -/
theorem coker_equiv_free_prod_torsion (A : Matrix (Fin m) (Fin n) ℤ)
    (U : Matrix (Fin m) (Fin m) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin m) (Fin n) ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hUAV : U * A * V = D) (hD : IsDiagRect D) :
    Nonempty (Coker A ≃+
      (Fin (freeRank (diagEntry D)) → ℤ) ×
        Π i : Fin (torsionInvariants (diagEntry D)).length,
          ZMod ((torsionInvariants (diagEntry D)).get i)) := by
  sorry

/-! ## Optional corollary (stretch): the free rank really is `n - rank A` -/

theorem freeRank_eq_sub_rank (A : Matrix (Fin m) (Fin n) ℤ)
    (U : Matrix (Fin m) (Fin m) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin m) (Fin n) ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hUAV : U * A * V = D) (hD : IsDiagRect D) :
    freeRank (diagEntry D) = n - A.rank := by
  sorry

/-! ## The computable checker -/

/-- Raw certificate as exported by Julia; `Uinv`/`Vinv` are the extra data that certify
unimodularity (Mathlib's `Matrix.det` cannot be evaluated beyond tiny sizes). -/
structure Certificate (m n : ℕ) where
  A : Matrix (Fin m) (Fin n) ℤ
  U : Matrix (Fin m) (Fin m) ℤ
  V : Matrix (Fin n) (Fin n) ℤ
  D : Matrix (Fin m) (Fin n) ℤ
  Uinv : Matrix (Fin m) (Fin m) ℤ
  Vinv : Matrix (Fin n) (Fin n) ℤ

/-- What the kernel evaluates: `U A V = D`, `U U⁻¹ = 1`, `V V⁻¹ = 1`, `D` diagonal,
divisibility chain on the diagonal. -/
def Certificate.check (c : Certificate m n) : Bool :=
  decide (c.U * c.A * c.V = c.D) && decide (c.U * c.Uinv = 1) && decide (c.V * c.Vinv = 1) &&
    decide (IsDiagRect c.D) && decide (IsChain (diagEntry c.D))

/-- Soundness: `check = true` ⟹ the group presented by `A` is the one read off `D`. -/
theorem Certificate.sound (c : Certificate m n) (h : c.check = true) :
    Nonempty (Coker c.A ≃+
      (Fin (freeRank (diagEntry c.D)) → ℤ) ×
        Π i : Fin (torsionInvariants (diagEntry c.D)).length,
          ZMod ((torsionInvariants (diagEntry c.D)).get i)) := by
  sorry

/-! ## Concrete instances (data = output of `scripts/export_snf.py`) -/

/-- Lists → matrices.  This glue is TRUSTED (it is part of what you must read to believe the
statement). -/
def toMat (m n : ℕ) (L : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (L.getD i []).getD j 0

def S3cert : Certificate 10 7 where
  A := toMat 10 7 Data.S3.A
  U := toMat 10 10 Data.S3.U
  V := toMat 7 7 Data.S3.V
  D := toMat 10 7 Data.S3.D
  Uinv := toMat 10 10 Data.S3.Uinv
  Vinv := toMat 7 7 Data.S3.Vinv

def S4cert : Certificate 54 32 where
  A := toMat 54 32 Data.S4.A
  U := toMat 54 54 Data.S4.U
  V := toMat 32 32 Data.S4.V
  D := toMat 54 32 Data.S4.D
  Uinv := toMat 54 54 Data.S4.Uinv
  Vinv := toMat 32 32 Data.S4.Vinv

/-- BC₂(S₃) ≅ ℤ/2 *given that `S3cert.A` is the paper's relation matrix*. -/
theorem S3_group :
    freeRank (diagEntry S3cert.D) = 0 ∧ torsionInvariants (diagEntry S3cert.D) = [2] ∧
    Nonempty (Coker S3cert.A ≃+ ZMod 2) := by
  sorry

/-- BC₂(S₄) ≅ (ℤ/2)³ *given that `S4cert.A` is the paper's relation matrix*. -/
theorem S4_group :
    freeRank (diagEntry S4cert.D) = 0 ∧ torsionInvariants (diagEntry S4cert.D) = [2, 2, 2] ∧
    Nonempty (Coker S4cert.A ≃+ (Fin 3 → ZMod 2)) := by
  sorry

end SNFCert
