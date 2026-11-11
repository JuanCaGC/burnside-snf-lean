import SNFCert.Instances
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open SNFCert
example : S4cert.U * S4cert.A * S4cert.V = S4cert.D := by decide +kernel
example : S4cert.U * S4cert.Uinv = 1 := by decide +kernel
example : S4cert.V * S4cert.Vinv = 1 := by decide +kernel
example : IsDiagRect S4cert.D := by decide +kernel
