import HexSmithTheory
import HexProbe.Data.D5

/-! Julia's certificate for D5, fed to hex's list checker; kernel-checked. -/
set_option profiler true
set_option profiler.threshold 200 in
theorem D5_hexCheck : Hex.Matrix.checkSmithList HexProbe.Data.D5.m HexProbe.Data.D5.n
    HexProbe.Data.D5.rows HexProbe.Data.D5.witness = true := by decide +kernel

#print axioms D5_hexCheck
/-- Soundness: the checked certificate gives hex's `IsSNF` for the literal matrix. -/
theorem D5_isSNF : Hex.Matrix.IsSNF (HexMatrixTheory.matrixOfLists HexProbe.Data.D5.m HexProbe.Data.D5.n HexProbe.Data.D5.rows)
    (HexSmithTheory.decodeWitness HexProbe.Data.D5.m HexProbe.Data.D5.n HexProbe.Data.D5.witness) :=
  HexSmithTheory.smith_of_check _ _ D5_hexCheck
#print axioms D5_isSNF
