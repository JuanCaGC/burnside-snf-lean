import SNFCert
open SNFCert

/-! Statement printing for the C10 audit -/
#check @coker_equiv_pi_zmod
#check @coker_equiv_free_prod_torsion
#check @Certificate.sound
#print Certificate.check
#check @S3_group
#check @S4_group
#check @C2S3_group
#print S3cert
#check @S3_check
#check @S4_check
#check @C2S3_check
#check @S3_dense_eq
#check @Sparse.check_of_dense
#print Sparse.SparseMat.toDense
#print axioms S3_check
#print axioms S4_check
#print axioms C2S3_check
#print axioms S3_dense_eq
#print axioms S4_dense_eq
#print axioms C2S3_dense_eq
#print axioms Sparse.check_of_dense
#print axioms Sparse.toMat_toDense
#print axioms Certificate.check_parts
#print axioms S3_UAV
#print axioms Roadmap.PsiS3.equiv
#print axioms Roadmap.PsiS3.equiv_mk
#print axioms Roadmap.cokerEquivOfCert
#check @Roadmap.PsiS3.equiv_mk
#check @Roadmap.thm52_S3_psi_iso
#check @Roadmap.thm52_S3_iso_BCModel
#check @Modular.actionEquiv
#check @Modular.Data.P2R2N2L2.aut0
#check @Modular.norton
#check @BC.declRelsP_eq
#check @BC.side_condition_iff
#check @BC.mem_relB2
#check @BC.BCModel.equivDecl
#print axioms BC.mem_relB2
#print axioms Modular.Data.P3R2N2L3.invariant0
