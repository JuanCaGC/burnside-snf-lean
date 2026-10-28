import SNFCert.Spike.Lists
open SNFCert.Spike SNFCert.Data.S3
theorem s3_kernel : check A U V D Uinv Vinv = true := by decide +kernel
