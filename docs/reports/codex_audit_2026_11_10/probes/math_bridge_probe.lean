import SNFCert.Roadmap.BridgeGeneral
import SNFCert.BC.BC2S4
import SNFCert.BC.BC2C2S3
import SNFCert.BC.BC2A5

/-!
REVIEW: audit-only consequences; no production changes.
The first example checks the actual action of theorem52 on every generator.
The next examples transfer existing model isomorphisms to the abstract quotient
without extra mathematical hypotheses. The last checks the n=0 symbol boundary.
-/

open SNFCert SNFCert.BC SNFCert.Roadmap.Thm52
open SNFCert.Roadmap.BridgeGeneral

example {G : Type} [Group G] [Fintype (Subgroup G)] {n : ℕ} (s : SNFCert.Roadmap.Thm52.Sym G n) :
    theorem52 (Submodule.Quotient.mk (Finsupp.single s 1)) =
      Submodule.Quotient.mk (Psi (Finsupp.single s 1)) := rfl

#check abstract_of_model s4E 2 BC2_S4
#check abstract_of_model c2s3E 2 BC2_C2S3
#check abstract_of_model a5E 2 BC2_A5

example {G : Type} [Group G] (s : SNFCert.Roadmap.Thm52.Sym G 0) : False := by
  have hpos := s.card_pos
  have hle := s.card_le
  omega

#print axioms SNFCert.Roadmap.BridgeGeneral.abstractEquivGeneral
#print axioms SNFCert.Roadmap.Thm52.theorem52
#print axioms SNFCert.Roadmap.RelBridge.map_relBC_eq_rowSpan
#print axioms SNFCert.Roadmap.Pontryagin.commonKernel_trivial_iff_closure_eq_top
#print axioms SNFCert.BC.BC2_A5
