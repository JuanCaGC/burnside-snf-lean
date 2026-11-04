import HexSmithTheory
import HexProbe.Data.C2xS3

/-! Julia's certificate for C2xS3, fed to hex's list checker; kernel-checked. -/
set_option profiler true
set_option profiler.threshold 200 in
theorem C2xS3_hexCheck : Hex.Matrix.checkSmithList HexProbe.Data.C2xS3.m HexProbe.Data.C2xS3.n
    HexProbe.Data.C2xS3.rows HexProbe.Data.C2xS3.witness = true := by decide +kernel

#print axioms C2xS3_hexCheck
/-- Soundness: the checked certificate gives hex's `IsSNF` for the literal matrix. -/
theorem C2xS3_isSNF : Hex.Matrix.IsSNF (HexMatrixTheory.matrixOfLists HexProbe.Data.C2xS3.m HexProbe.Data.C2xS3.n HexProbe.Data.C2xS3.rows)
    (HexSmithTheory.decodeWitness HexProbe.Data.C2xS3.m HexProbe.Data.C2xS3.n HexProbe.Data.C2xS3.witness) :=
  HexSmithTheory.smith_of_check _ _ C2xS3_hexCheck
#print axioms C2xS3_isSNF
