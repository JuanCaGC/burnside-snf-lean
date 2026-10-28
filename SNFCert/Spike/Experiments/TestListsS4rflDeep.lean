import SNFCert.Spike.Lists
set_option maxRecDepth 1000000
open SNFCert.Spike SNFCert.Data.S4
theorem s4_rfl : check A U V D Uinv Vinv = true := rfl
