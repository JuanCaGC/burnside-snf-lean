import SNFCert.Checker
import SNFCert.Data.Snf
/-! OUR dense checker on S4, the three conjuncts of `Certificate.check` timed separately (kernel, `decide +kernel`),
for comparison with hex's `checkSmithList` (experiments/hexprobe/HexProbe/Check/S4.lean). Run from the repo root. -/
open SNFCert Matrix
set_option profiler true
set_option profiler.threshold 500
def c : Certificate 54 32 where
  A := toMat 54 32 Data.S4.A
  U := toMat 54 54 Data.S4.U
  V := toMat 32 32 Data.S4.V
  D := toMat 54 32 Data.S4.D
  Uinv := toMat 54 54 Data.S4.Uinv
  Vinv := toMat 32 32 Data.S4.Vinv
theorem UAV : c.U * c.A * c.V = c.D := by decide +kernel
theorem UUinv : c.U * c.Uinv = 1 := by decide +kernel
theorem VVinv : c.V * c.Vinv = 1 := by decide +kernel
theorem diag : IsDiagRect c.D := by decide +kernel
