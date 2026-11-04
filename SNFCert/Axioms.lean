import SNFCert.Instances
import SNFCert.InstancesC2S3
import SNFCert.BC.BC2S3
import SNFCert.SparseInstances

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
