import SNFCert.Sparse.Bridge
import SNFCert.Data.Sparse.S3
import SNFCert.Data.Sparse.S4
import SNFCert.Data.Sparse.C2xS3

/-!
# Sparse certificates: S₃, S₄, C₂×S₃  (Task C1; split out of `SparseInstances.lean` in Task R1)

The three smallest certificates, in their own module so that the legacy dense instances
(`SNFCert/Instances.lean`, `SNFCert/InstancesC2S3.lean`) can import them without waiting for the big ones
(S₅, S₆, …) in `SparseInstances.lean`.  Contents and statements are exactly those of the former sections
`S3`, `S4`, `C2xS3` of `SparseInstances.lean` (moved, not changed).
-/

open Matrix

namespace SNFCert
namespace Sparse

/-! ## S3 : 10 × 7, group ℤ/2 -/

def S3scert : SparseCertificate 10 7 where
  A := Data.Sparse.S3.A
  U := Data.Sparse.S3.U
  V := Data.Sparse.S3.V
  Uinv := Data.Sparse.S3.Uinv
  Vinv := Data.Sparse.S3.Vinv
  T := Data.Sparse.S3.T
  d := Data.Sparse.S3.d

theorem S3_shape : S3scert.checkShape = true := by decide +kernel
theorem S3_UA : S3scert.checkUA = true := by decide +kernel
theorem S3_TV : S3scert.checkTV = true := by decide +kernel
theorem S3_UUinv : S3scert.checkUUinv = true := by decide +kernel
theorem S3_VVinv : S3scert.checkVVinv = true := by decide +kernel

theorem S3_sparse_check : S3scert.check = true :=
  SparseCertificate.check_of_parts S3_shape S3_UA S3_TV S3_UUinv S3_VVinv

theorem S3_sparse_invariants :
    freeRank (diagEntry (SparseMat.toMat 10 7 S3scert.D)) = 0 ∧
      torsionInvariants (diagEntry (SparseMat.toMat 10 7 S3scert.D)) = [2] := by
  decide +kernel

/-- `ℤ^7 / rowspan(A)` is `ℤ/2` (as `Π i : Fin L.length, ZMod (L.get i)` with
`L` the torsion invariants), via the sparse checker. -/
theorem S3_sparse_group :
    Nonempty (Coker (SparseMat.toMat 10 7 Data.Sparse.S3.A) ≃+
      Π i : Fin ([2]).length, ZMod (([2]).get i)) :=
  S3scert.sound_of_invariants S3_sparse_check _ S3_sparse_invariants.1 S3_sparse_invariants.2

/-! ## S4 : 54 × 32, group (ℤ/2)³ -/

def S4scert : SparseCertificate 54 32 where
  A := Data.Sparse.S4.A
  U := Data.Sparse.S4.U
  V := Data.Sparse.S4.V
  Uinv := Data.Sparse.S4.Uinv
  Vinv := Data.Sparse.S4.Vinv
  T := Data.Sparse.S4.T
  d := Data.Sparse.S4.d

theorem S4_shape : S4scert.checkShape = true := by decide +kernel
theorem S4_UA : S4scert.checkUA = true := by decide +kernel
theorem S4_TV : S4scert.checkTV = true := by decide +kernel
theorem S4_UUinv : S4scert.checkUUinv = true := by decide +kernel
theorem S4_VVinv : S4scert.checkVVinv = true := by decide +kernel

theorem S4_sparse_check : S4scert.check = true :=
  SparseCertificate.check_of_parts S4_shape S4_UA S4_TV S4_UUinv S4_VVinv

theorem S4_sparse_invariants :
    freeRank (diagEntry (SparseMat.toMat 54 32 S4scert.D)) = 0 ∧
      torsionInvariants (diagEntry (SparseMat.toMat 54 32 S4scert.D)) = [2, 2, 2] := by
  decide +kernel

/-- `ℤ^32 / rowspan(A)` is `(ℤ/2)³` (as `Π i : Fin L.length, ZMod (L.get i)` with
`L` the torsion invariants), via the sparse checker. -/
theorem S4_sparse_group :
    Nonempty (Coker (SparseMat.toMat 54 32 Data.Sparse.S4.A) ≃+
      Π i : Fin ([2, 2, 2]).length, ZMod (([2, 2, 2]).get i)) :=
  S4scert.sound_of_invariants S4_sparse_check _ S4_sparse_invariants.1 S4_sparse_invariants.2

/-! ## C2xS3 : 59 × 42, group (ℤ/2)⁵ × ℤ/4 -/

def C2xS3scert : SparseCertificate 59 42 where
  A := Data.Sparse.C2xS3.A
  U := Data.Sparse.C2xS3.U
  V := Data.Sparse.C2xS3.V
  Uinv := Data.Sparse.C2xS3.Uinv
  Vinv := Data.Sparse.C2xS3.Vinv
  T := Data.Sparse.C2xS3.T
  d := Data.Sparse.C2xS3.d

theorem C2xS3_shape : C2xS3scert.checkShape = true := by decide +kernel
theorem C2xS3_UA : C2xS3scert.checkUA = true := by decide +kernel
theorem C2xS3_TV : C2xS3scert.checkTV = true := by decide +kernel
theorem C2xS3_UUinv : C2xS3scert.checkUUinv = true := by decide +kernel
theorem C2xS3_VVinv : C2xS3scert.checkVVinv = true := by decide +kernel

theorem C2xS3_sparse_check : C2xS3scert.check = true :=
  SparseCertificate.check_of_parts C2xS3_shape C2xS3_UA C2xS3_TV C2xS3_UUinv C2xS3_VVinv

theorem C2xS3_sparse_invariants :
    freeRank (diagEntry (SparseMat.toMat 59 42 C2xS3scert.D)) = 0 ∧
      torsionInvariants (diagEntry (SparseMat.toMat 59 42 C2xS3scert.D)) = [2, 2, 2, 2, 2, 4] := by
  decide +kernel

/-- `ℤ^42 / rowspan(A)` is `(ℤ/2)⁵ × ℤ/4` (as `Π i : Fin L.length, ZMod (L.get i)` with
`L` the torsion invariants), via the sparse checker. -/
theorem C2xS3_sparse_group :
    Nonempty (Coker (SparseMat.toMat 59 42 Data.Sparse.C2xS3.A) ≃+
      Π i : Fin ([2, 2, 2, 2, 2, 4]).length, ZMod (([2, 2, 2, 2, 2, 4]).get i)) :=
  C2xS3scert.sound_of_invariants C2xS3_sparse_check _ C2xS3_sparse_invariants.1 C2xS3_sparse_invariants.2

end Sparse
end SNFCert
