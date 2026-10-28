import SNFCert.Spike.Lists
import SNFCert.Toy

/-! Phase 0 spike: the real S_3 and S_4 certificates, checked by the Lean kernel.
Trust: the kernel only (`decide +kernel` adds no axioms). Unimodularity is certified by
exhibiting integer inverses (`U * Uinv = 1`), not by evaluating `Matrix.det`. -/

open SNFCert.Spike

theorem S3_checks :
    check SNFCert.Data.S3.A SNFCert.Data.S3.U SNFCert.Data.S3.V SNFCert.Data.S3.D
      SNFCert.Data.S3.Uinv SNFCert.Data.S3.Vinv = true := by decide +kernel

theorem S4_checks :
    check SNFCert.Data.S4.A SNFCert.Data.S4.U SNFCert.Data.S4.V SNFCert.Data.S4.D
      SNFCert.Data.S4.Uinv SNFCert.Data.S4.Vinv = true := by decide +kernel

#print axioms S3_checks
#print axioms S4_checks
#print axioms SNFCert.Toy.toyEquiv
