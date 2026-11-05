import SNFCert.Roadmap.Thm52Cross
import SNFCert.Roadmap.PsiS3
import SNFCert.NegativeTests

/-! Extra `#print axioms` lines for the CI axioms gate (`scripts/ci.sh`), on top of `SNFCert/Axioms.lean`.
    Kept outside the Lean libraries so it is not part of `lake build`; run with `lake env lean ci/AxiomsExtra.lean`. -/
#print axioms SNFCert.Roadmap.thm52_S3_iso_BCModel
#print axioms SNFCert.Roadmap.thm52_S4_iso_BCModel
#print axioms SNFCert.Roadmap.thm52_C2S3_iso_BCModel
#print axioms SNFCert.Roadmap.thm52_S3_psi_iso
#print axioms SNFCert.NegativeTests.mutA_rejected
#print axioms SNFCert.NegativeTests.mutU_rejected
#print axioms SNFCert.NegativeTests.mutDdiag_rejected
