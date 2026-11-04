import SNFCert.Checker
import SNFCert.Data.C2S3
/-! OUR dense checker on C2xS3, the three conjuncts of `Certificate.check` timed separately (kernel, `decide +kernel`),
for comparison with hex's `checkSmithList` (experiments/hexprobe/HexProbe/Check/C2xS3.lean). Run from the repo root. -/
open SNFCert Matrix
set_option profiler true
set_option profiler.threshold 500
def c : Certificate 59 42 where
  A := toMat 59 42 Data.C2xS3.A
  U := toMat 59 59 Data.C2xS3.U
  V := toMat 42 42 Data.C2xS3.V
  D := toMat 59 42 Data.C2xS3.D
  Uinv := toMat 59 59 Data.C2xS3.Uinv
  Vinv := toMat 42 42 Data.C2xS3.Vinv
theorem UAV : c.U * c.A * c.V = c.D := by decide +kernel
theorem UUinv : c.U * c.Uinv = 1 := by decide +kernel
theorem VVinv : c.V * c.Vinv = 1 := by decide +kernel
theorem diag : IsDiagRect c.D := by decide +kernel
