import HexSmithTheory
import HexProbe.Data.S5

/-! Julia's certificate for S5, fed to hex's list checker; kernel-checked. -/
set_option profiler true
set_option profiler.threshold 200 in
theorem S5_hexCheck : Hex.Matrix.checkSmithList HexProbe.Data.S5.m HexProbe.Data.S5.n
    HexProbe.Data.S5.rows HexProbe.Data.S5.witness = true := by decide +kernel

#print axioms S5_hexCheck
/-- Soundness: the checked certificate gives hex's `IsSNF` for the literal matrix. -/
theorem S5_isSNF : Hex.Matrix.IsSNF (HexMatrixTheory.matrixOfLists HexProbe.Data.S5.m HexProbe.Data.S5.n HexProbe.Data.S5.rows)
    (HexSmithTheory.decodeWitness HexProbe.Data.S5.m HexProbe.Data.S5.n HexProbe.Data.S5.witness) :=
  HexSmithTheory.smith_of_check _ _ S5_hexCheck
#print axioms S5_isSNF
