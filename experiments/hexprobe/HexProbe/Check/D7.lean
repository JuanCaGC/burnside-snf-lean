import HexSmithTheory
import HexProbe.Data.D7

/-! Julia's certificate for D7, fed to hex's list checker; kernel-checked. -/
set_option profiler true
set_option profiler.threshold 200 in
theorem D7_hexCheck : Hex.Matrix.checkSmithList HexProbe.Data.D7.m HexProbe.Data.D7.n
    HexProbe.Data.D7.rows HexProbe.Data.D7.witness = true := by decide +kernel

#print axioms D7_hexCheck
/-- Soundness: the checked certificate gives hex's `IsSNF` for the literal matrix. -/
theorem D7_isSNF : Hex.Matrix.IsSNF (HexMatrixTheory.matrixOfLists HexProbe.Data.D7.m HexProbe.Data.D7.n HexProbe.Data.D7.rows)
    (HexSmithTheory.decodeWitness HexProbe.Data.D7.m HexProbe.Data.D7.n HexProbe.Data.D7.witness) :=
  HexSmithTheory.smith_of_check _ _ D7_hexCheck
#print axioms D7_isSNF
