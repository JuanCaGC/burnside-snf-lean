import SNFCert.Instances
import SNFCert.InstancesC2S3
import SNFCert.BC.BC2S3
import SNFCert.SparseInstances
import SNFCert.BC.BC2C2S3
import SNFCert.BC.BC2S4
import SNFCert.BC.BC2A5
import SNFCert.BC.StageF.S4.Glue
import SNFCert.BC.StageF.C2xS3.Glue
import SNFCert.BC.Clean
import SNFCert.BC.Declarative
import SNFCert.BC.SideCondition
import SNFCert.BC.SymbolFacts
import SNFCert.Cert.Target

/-! Axiom audit: expected `propext, Classical.choice, Quot.sound` only. -/
#print axioms SNFCert.coker_equiv_pi_zmod
#print axioms SNFCert.coker_equiv_free_prod_torsion
#print axioms SNFCert.Certificate.sound
#print axioms SNFCert.S3_group
#print axioms SNFCert.S4_group
#print axioms SNFCert.C2S3_group

/-! Sparse checker (Task C1). -/
#print axioms SNFCert.Sparse.toMat_mulS
#print axioms SNFCert.Sparse.SparseCertificate.sound
#print axioms SNFCert.Sparse.SparseCertificate.sound_of_invariants
#print axioms SNFCert.Sparse.S3_sparse_group
#print axioms SNFCert.Sparse.S4_sparse_group
#print axioms SNFCert.Sparse.C2xS3_sparse_group
#print axioms SNFCert.Sparse.A5_sparse_group
#print axioms SNFCert.Sparse.D5_sparse_group
#print axioms SNFCert.Sparse.D7_sparse_group
#print axioms SNFCert.Sparse.S5_sparse_group
#print axioms SNFCert.Sparse.S6_sparse_group
#print axioms SNFCert.Sparse.S4cert_corrupt_check
#print axioms SNFCert.Sparse.S6cert_corrupt_check
#print axioms SNFCert.BC.BC2_S3

/-! Staged kernel proofs from the definition (Task C7). -/
#print axioms SNFCert.BC.BC2_C2S3
#print axioms SNFCert.BC.Stage.C2xS3.rows_eq
#print axioms SNFCert.BC.Stage.C2xS3.symbols_eq
#print axioms SNFCert.BC.BC2_S4
#print axioms SNFCert.BC.Stage.S4.rows_eq
#print axioms SNFCert.BC.Stage.S4.symbols_eq

/-! Foundations of the BC model (Task C9). -/
#print axioms SNFCert.rowLattice_dropTrivialRows
#print axioms SNFCert.rowSpan_relMatrix
#print axioms SNFCert.SparseRow.coeff_normalize
#print axioms SNFCert.BC.BCModel.equivRaw
#print axioms SNFCert.BC.GTab.lattice_decl
#print axioms SNFCert.BC.BCModel.equivDecl
#print axioms SNFCert.BC.mem_charSpan_iff
#print axioms SNFCert.BC.zmod_graph
#print axioms SNFCert.BC.side_condition_iff
#print axioms SNFCert.BC.subgroups_spec
#print axioms SNFCert.BC.closure_spec
#print axioms SNFCert.BC.symbol_spec
#print axioms SNFCert.BC.GroupEnum.isGroupTab
#print axioms SNFCert.BC.declRelsP_eq
#print axioms SNFCert.BC.BCModel.equivDeclP
-- task R9 (fast staging, A5)
#print axioms SNFCert.BC.BC2_A5
#print axioms SNFCert.BC.StageF.A5.rows_mem
#print axioms SNFCert.BC.StageF.A5.symbols_eq
#print axioms SNFCert.BC.StageF.A5.chunks_inRange
#print axioms SNFCert.BC.StageF.S4.rows_mem
#print axioms SNFCert.BC.StageF.C2xS3.rows_mem
#print axioms SNFCert.BC.closureB_eq
#print axioms SNFCert.BC.mulP_eq
#print axioms SNFCert.BC.ivP_eq
#print axioms SNFCert.BC.GTab.newOfB_eq
#print axioms SNFCert.BC.chunkF_eq
#print axioms SNFCert.BC.mem_relationRows_stage
#print axioms SNFCert.BC.BCModel.nonempty_equiv_of_mem_iff
#print axioms SNFCert.BC.GroupEnum.tab_stage
-- task L6 (target matrix, strict mode)
#print axioms SNFCert.Cert.sparse_group_target
#print axioms SNFCert.Cert.dense_group_target
#print axioms SNFCert.Cert.sparse_group_list
#print axioms SNFCert.Cert.dense_group_list
#print axioms SNFCert.Cert.strictify
