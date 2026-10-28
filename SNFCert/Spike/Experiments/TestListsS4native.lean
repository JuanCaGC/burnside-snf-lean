import SNFCert.Spike.Lists
open SNFCert.Spike SNFCert.Data.S4
theorem s4_native : check A U V D Uinv Vinv = true := by native_decide
#print axioms s4_native
