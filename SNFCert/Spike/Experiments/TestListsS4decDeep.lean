import SNFCert.Spike.Lists
set_option maxRecDepth 1000000
open SNFCert.Spike SNFCert.Data.S4
theorem s4_decide : check A U V D Uinv Vinv = true := by decide
