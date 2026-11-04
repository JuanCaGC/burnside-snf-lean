import HexSmithTheory
import HexProbe.Data.S4

/-! Julia's certificate for S4, fed to hex's list checker; kernel-checked. -/
set_option profiler true
set_option profiler.threshold 200 in
theorem S4_hexCheck : Hex.Matrix.checkSmithList HexProbe.Data.S4.m HexProbe.Data.S4.n
    HexProbe.Data.S4.rows HexProbe.Data.S4.witness = true := by decide +kernel

#print axioms S4_hexCheck
/-- Soundness: the checked certificate gives hex's `IsSNF` for the literal matrix. -/
theorem S4_isSNF : Hex.Matrix.IsSNF (HexMatrixTheory.matrixOfLists HexProbe.Data.S4.m HexProbe.Data.S4.n HexProbe.Data.S4.rows)
    (HexSmithTheory.decodeWitness HexProbe.Data.S4.m HexProbe.Data.S4.n HexProbe.Data.S4.witness) :=
  HexSmithTheory.smith_of_check _ _ S4_hexCheck
#print axioms S4_isSNF
