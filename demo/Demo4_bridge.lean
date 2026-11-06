import SNFCert.Roadmap.BridgeGeneral

/-!
# Demo 4 — the general bridge `bridge_general`

Run from the project root:  `lake env lean demo/Demo4_bridge.lean`

`bridge_general E n` : the ABSTRACT group `BC_n(G) = FreeSym G n ⧸ relBC true` (symbols (H,Y,β), relations (C),(V),(4.1),(4.2))
is isomorphic (as an abstract group) to the executable model `BCModel n E`, for EVERY enumerated finite group.
This module is imported (already built); we only print statements and axioms.
-/

open SNFCert SNFCert.Roadmap.BridgeGeneral

#check @bridge_general
#print axioms bridge_general
#check @BCModel_enum_independent
#print axioms BCModel_enum_independent

-- S₃ sanity, n = 2
#check @BC2_S3_abstract_general        -- BC₂(S₃) (abstract, from the paper) ≃+ ZMod 2
#print axioms BC2_S3_abstract_general
#check @colEquiv_phi                   -- the general dictionary agrees with B2's hand-built one
#print axioms colEquiv_phi
#check @S3_sizes
