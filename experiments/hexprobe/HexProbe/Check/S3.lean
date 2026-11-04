import HexSmithTheory
import HexProbe.Data.S3

/-! Julia's certificate for S3, fed to hex's list checker; kernel-checked. -/
set_option profiler true
set_option profiler.threshold 200 in
theorem S3_hexCheck : Hex.Matrix.checkSmithList HexProbe.Data.S3.m HexProbe.Data.S3.n
    HexProbe.Data.S3.rows HexProbe.Data.S3.witness = true := by decide +kernel

#print axioms S3_hexCheck
/-- Soundness: the checked certificate gives hex's `IsSNF` for the literal matrix. -/
theorem S3_isSNF : Hex.Matrix.IsSNF (HexMatrixTheory.matrixOfLists HexProbe.Data.S3.m HexProbe.Data.S3.n HexProbe.Data.S3.rows)
    (HexSmithTheory.decodeWitness HexProbe.Data.S3.m HexProbe.Data.S3.n HexProbe.Data.S3.witness) :=
  HexSmithTheory.smith_of_check _ _ S3_hexCheck
#print axioms S3_isSNF
