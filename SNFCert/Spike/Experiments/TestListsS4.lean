import SNFCert.Spike.Lists
open SNFCert.Spike SNFCert.Data.S4
theorem s4_kernel : check A U V D Uinv Vinv = true := by decide +kernel
