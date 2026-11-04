import HexSmithTheory
import HexProbe.Data.A5

/-! Julia's certificate for A5, fed to hex's list checker; kernel-checked. -/
set_option profiler true
set_option profiler.threshold 200 in
theorem A5_hexCheck : Hex.Matrix.checkSmithList HexProbe.Data.A5.m HexProbe.Data.A5.n
    HexProbe.Data.A5.rows HexProbe.Data.A5.witness = true := by decide +kernel

#print axioms A5_hexCheck
/-- Soundness: the checked certificate gives hex's `IsSNF` for the literal matrix. -/
theorem A5_isSNF : Hex.Matrix.IsSNF (HexMatrixTheory.matrixOfLists HexProbe.Data.A5.m HexProbe.Data.A5.n HexProbe.Data.A5.rows)
    (HexSmithTheory.decodeWitness HexProbe.Data.A5.m HexProbe.Data.A5.n HexProbe.Data.A5.witness) :=
  HexSmithTheory.smith_of_check _ _ A5_hexCheck
#print axioms A5_isSNF
