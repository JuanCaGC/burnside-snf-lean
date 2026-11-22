import SNFCert.Instances
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open SNFCert.Sparse
example : S4scert.checkShape = true := by decide +kernel
example : S4scert.checkUA = true := by decide +kernel
example : S4scert.checkTV = true := by decide +kernel
example : S4scert.checkUUinv = true := by decide +kernel
example : S4scert.checkVVinv = true := by decide +kernel
