import SNFCert.Roadmap.Thm52Cross
import SNFCert.Roadmap.PsiS3
import SNFCert.NegativeTests
import SNFCert.AbstractExamples

/-! Extra `#print axioms` lines for the CI axioms gate (`scripts/ci.sh`), on top of `SNFCert/Axioms.lean`.
    Kept outside the Lean libraries so it is not part of `lake build`; run with `lake env lean ci/AxiomsExtra.lean`. -/
#print axioms SNFCert.Roadmap.thm52_S3_iso_BCModel
#print axioms SNFCert.Roadmap.thm52_S4_iso_BCModel
#print axioms SNFCert.Roadmap.thm52_C2S3_iso_BCModel
#print axioms SNFCert.Roadmap.thm52_S3_psi_iso
#print axioms SNFCert.NegativeTests.mutA_rejected
#print axioms SNFCert.NegativeTests.mutU_rejected
#print axioms SNFCert.NegativeTests.mutDdiag_rejected
/-! Abstract group of the paper (general bridge + model computations) and the explicit form of Theorem 5.2. -/
#print axioms SNFCert.Roadmap.BridgeGeneral.bridge_general
#print axioms SNFCert.Roadmap.BridgeGeneral.BC2_S3_abstract_general
#print axioms SNFCert.AbstractExamples.BC2_S4_abstract
#print axioms SNFCert.AbstractExamples.BCprime2_S4_abstract
#print axioms SNFCert.AbstractExamples.BC2_C2S3_abstract
#print axioms SNFCert.AbstractExamples.BCprime2_C2S3_abstract
#print axioms SNFCert.AbstractExamples.BC2_A5_abstract
#print axioms SNFCert.AbstractExamples.BCprime2_A5_abstract
#print axioms SNFCert.Roadmap.Thm52.theorem52_mk
#print axioms SNFCert.Roadmap.Thm52.theorem52_symm_mk
