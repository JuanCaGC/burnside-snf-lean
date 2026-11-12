import SNFCert.NegativeTests
import SNFCert.Instances
import SNFCert.InstancesC2S3
import SNFCert.Modular.All
import SNFCert.BC.Stage.S4
import SNFCert.BC.Stage.C2xS3
import SNFCert.BC.BC2S3

/-!
# Negative tests for the code merged on 2026-11-04/05 (task C10)

The same idea as `NegativeTests.lean` (task C5): a checker that never says `false` would pass every positive test, so we
corrupt ONE datum at a time and prove, by `decide +kernel`, that the new machinery notices.  Three groups of tests:

1. **The R1 bridge is falsifiable** (`SNFCert/Sparse/Bridge.lean`, `S*_dense_eq` in `Instances*.lean`).  The legacy dense
   statements `S3_check`, `S4_check`, `C2S3_check` now follow from `dense data = toDense (sparse data)`.  Here: if one entry of
   the *dense* list, or of the *sparse* data, is changed, that list equality is false (so `S*_dense_eq` is not vacuous and
   could not have been proved for a different matrix).
2. **The sparse checker rejects corrupted sparse certificates** (`SparseCertificate.check = false`) for each of the seven
   data fields `A U V Uinv Vinv T d` of the `S₃` certificate.
3. **The R6 modular certificates reject corrupted data** (`SNFCert/Modular/Data/*`): a changed relation matrix `R` or a changed
   permutation breaks Certificate A (`R * P = X * R`); a changed `Q`, `S` breaks the reduction certificate; a changed
   `SB` breaks the chain certificate.

All mutations are applied to the exported data by the helpers below; every mutated object has the same shape as the original
(so rejection is not due to a shape error), and positive controls show the helpers change exactly the intended entry.
Nothing here is used by the main theorems.  Imported by the root only so that `lake build` re-runs the tests.
-/

open Matrix

namespace SNFCert
namespace NegativeTestsC10

open Sparse

/-! ## Helpers (not part of the trusted base) -/

/-- Add `2` to the value of the `k`-th stored pair of row `i` of a sparse matrix (keeps the column pattern; `±1 ↦ ∓1+2`, never
creates a zero value for the entries used below). -/
def bumpS (X : SparseMat) (i k : ℕ) : SparseMat :=
  X.mapIdx fun r row => if r = i then row.mapIdx fun c p => if c = k then (p.1, p.2 + 2) else p else row

/-- Add `1` to entry `(i, j)` of a matrix over a ring with decidable equality. -/
def bumpM {R : Type*} [Ring R] [DecidableEq R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (i : Fin m) (k : Fin n) :
    Matrix (Fin m) (Fin n) R := M + Matrix.of fun r c => if r = i ∧ c = k then 1 else 0

/-! ## 1. The R1 bridge is falsifiable -/

/-- positive controls for the sparse helper: it changes exactly the targeted pair. -/
example : bumpS Data.Sparse.S3.A 0 0 ≠ Data.Sparse.S3.A := by decide +kernel
example : (bumpS Data.Sparse.S3.A 0 0).getD 1 [] = Data.Sparse.S3.A.getD 1 [] := by decide +kernel

/-- S₃: changing one entry of the dense list `Data.S3.A` / `U` / `V` / `D` / `Uinv` / `Vinv`, or the sparse list, breaks
the equality used by `S3_check`. -/
theorem S3_dense_A_falsifiable :
    ¬ (SparseMat.toDense 10 7 Data.Sparse.S3.A = NegativeTests.bump Data.S3.A 0 0) := by decide +kernel
theorem S3_dense_U_falsifiable :
    ¬ (SparseMat.toDense 10 10 Data.Sparse.S3.U = NegativeTests.bump Data.S3.U 2 2) := by decide +kernel
theorem S3_dense_V_falsifiable :
    ¬ (SparseMat.toDense 7 7 Data.Sparse.S3.V = NegativeTests.bump Data.S3.V 3 3) := by decide +kernel
theorem S3_dense_D_falsifiable :
    ¬ (SparseMat.toDense 10 7 (diagS 10 Data.Sparse.S3.d) = NegativeTests.bump Data.S3.D 6 6) := by decide +kernel
theorem S3_dense_Uinv_falsifiable :
    ¬ (SparseMat.toDense 10 10 Data.Sparse.S3.Uinv = NegativeTests.bump Data.S3.Uinv 4 4) := by decide +kernel
theorem S3_dense_Vinv_falsifiable :
    ¬ (SparseMat.toDense 7 7 Data.Sparse.S3.Vinv = NegativeTests.bump Data.S3.Vinv 1 1) := by decide +kernel
theorem S3_sparse_A_falsifiable :
    ¬ (SparseMat.toDense 10 7 (bumpS Data.Sparse.S3.A 0 0) = Data.S3.A) := by decide +kernel
theorem S3_sparse_U_falsifiable :
    ¬ (SparseMat.toDense 10 10 (bumpS Data.Sparse.S3.U 2 0) = Data.S3.U) := by decide +kernel

/-- S₄ and C₂×S₃ (the other two legacy files): the same for the matrix `A`, both directions. -/
theorem S4_dense_A_falsifiable :
    ¬ (SparseMat.toDense 54 32 Data.Sparse.S4.A = NegativeTests.bump Data.S4.A 0 0) := by decide +kernel
theorem S4_sparse_A_falsifiable :
    ¬ (SparseMat.toDense 54 32 (bumpS Data.Sparse.S4.A 0 0) = Data.S4.A) := by decide +kernel
theorem C2S3_dense_A_falsifiable :
    ¬ (SparseMat.toDense 59 42 Data.Sparse.C2xS3.A = NegativeTests.bump Data.C2xS3.A 0 0) := by decide +kernel
theorem C2S3_sparse_A_falsifiable :
    ¬ (SparseMat.toDense 59 42 (bumpS Data.Sparse.C2xS3.A 0 0) = Data.C2xS3.A) := by decide +kernel

/-! ## 2. The sparse checker rejects corrupted sparse certificates (S₃) -/

/-- The S₃ sparse certificate with one field replaced. -/
def S3A' : SparseCertificate 10 7 := { Sparse.S3scert with A := bumpS Data.Sparse.S3.A 0 0 }
def S3U' : SparseCertificate 10 7 := { Sparse.S3scert with U := bumpS Data.Sparse.S3.U 2 0 }
def S3V' : SparseCertificate 10 7 := { Sparse.S3scert with V := bumpS Data.Sparse.S3.V 2 0 }
def S3Uinv' : SparseCertificate 10 7 := { Sparse.S3scert with Uinv := bumpS Data.Sparse.S3.Uinv 2 0 }
def S3Vinv' : SparseCertificate 10 7 := { Sparse.S3scert with Vinv := bumpS Data.Sparse.S3.Vinv 2 0 }
def S3T' : SparseCertificate 10 7 := { Sparse.S3scert with T := bumpS Data.Sparse.S3.T 0 0 }
def S3d' : SparseCertificate 10 7 := { Sparse.S3scert with d := Data.Sparse.S3.d.map (· + 1) }

theorem S3A'_rejected : S3A'.check = false := by decide +kernel
theorem S3U'_rejected : S3U'.check = false := by decide +kernel
theorem S3V'_rejected : S3V'.check = false := by decide +kernel
theorem S3Uinv'_rejected : S3Uinv'.check = false := by decide +kernel
theorem S3Vinv'_rejected : S3Vinv'.check = false := by decide +kernel
theorem S3T'_rejected : S3T'.check = false := by decide +kernel
theorem S3d'_rejected : S3d'.check = false := by decide +kernel

/-- positive control: the unmodified certificate is accepted (so `false` above is due to the corruption). -/
example : Sparse.S3scert.check = true := Sparse.S3_sparse_check

/-! ## 3. The modular certificates reject corrupted data (R6) -/

namespace P2

open SNFCert.Modular SNFCert.Modular.Data.P2R2N2L2

/-- Certificate A: the true statement for `R` and `sig0`, and it fails when one relation entry changes. -/
example : R * permMat sig0 = permMat pi0 * R := certA0
theorem R_corrupt : ¬ (bumpM R 0 1 * permMat sig0 = permMat pi0 * bumpM R 0 1) := by decide +kernel
/-- a non-bijective "permutation" (the image list repeats a value) is not a symmetry of the relations. -/
theorem sig_corrupt : ¬ (R * permMat ![2, 1, 1] = permMat pi0 * R) := by decide +kernel
/-- Reduction certificate: `Rk * Q = 0` and `S * Q = 1` fail when `Q` changes. -/
theorem Q_corrupt_RQ : ¬ (Rk * bumpM Q 0 0 = 0) := by decide +kernel
theorem Q_corrupt_SQ : ¬ (S * bumpM Q 1 0 = 1) := by decide +kernel
/-- Chain certificate: `ρᵀ T = T SB` fails when `SB` changes. -/
theorem SB_corrupt : ¬ ((A0)ᵀ * T = T * bumpM SB0 0 0) := by decide +kernel
theorem A_corrupt : ¬ ((bumpM A0 0 0)ᵀ * T = T * SB0) := by decide +kernel

end P2

namespace P3

open SNFCert.Modular SNFCert.Modular.Data.P3R2N2L3

example : R * permMat sig0 = permMat pi0 * R := certA0
theorem R_corrupt : ¬ (bumpM R 0 0 * permMat sig0 = permMat pi0 * bumpM R 0 0) := by decide +kernel
theorem sig_corrupt : ¬ (R * permMat (Function.update sig0 0 1) = permMat pi0 * R) := by decide +kernel
theorem Q_corrupt_RQ : ¬ (Rk * bumpM Q 0 0 = 0) := by decide +kernel
theorem Q_corrupt_SQ : ¬ (S * bumpM Q 8 0 = 1) := by decide +kernel   -- `S` has a 1 at (0, 8)
theorem SB_corrupt : ¬ ((A0)ᵀ * T = T * bumpM SB0 0 0) := by decide +kernel
theorem A_corrupt : ¬ ((bumpM A0 0 0)ᵀ * T = T * SB0) := by decide +kernel

end P3

/-! ## 4. A convention of C9 made checkable: the symbol lists have no repetitions

`BC.genVec syms s` (C9, `Declarative.lean`) is the basis vector at the FIRST occurrence of `s` in `syms`; C9 notes that "`syms`
has no repetition" was then unproved in general; `Roadmap.SymBridge.symbols_nodup` now proves it for every `GroupEnum` and `n`.
Here it is also checked directly for S₃, S₄ and C₂×S₃ (so for these groups the column named by a symbol is unique). -/

theorem S3_symbols_nodup : (BC.s3E.tab.symbols 2).Nodup := by decide +kernel
theorem S4_symbols_nodup : BC.Stage.S4.symsAll.Nodup := by decide +kernel
theorem C2S3_symbols_nodup : BC.Stage.C2xS3.symsAll.Nodup := by decide +kernel

end NegativeTestsC10
end SNFCert

#print axioms SNFCert.NegativeTestsC10.S3_dense_A_falsifiable
#print axioms SNFCert.NegativeTestsC10.S3A'_rejected
#print axioms SNFCert.NegativeTestsC10.P3.R_corrupt
