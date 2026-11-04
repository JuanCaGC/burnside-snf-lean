import HexSmithTheory
import HexProbe.Bridge.S3

/-! `#print axioms` audit of the hex theorems we rely on, plus the concrete `by smith` theorem for S3. -/
#print axioms HexSmithTheory.smith_of_check
#print axioms HexSmithTheory.smith_of_checkList
#print axioms HexSmithTheory.smith_equiv_of_checkList
#print axioms HexSmithTheory.Checked.quotient
#print axioms Hex.Matrix.snfCert_sound
#print axioms Hex.Matrix.checkSmithList
#print axioms S3_smith
#print axioms HexProbe.hexToFreeTorsion
#print axioms HexProbe.S3_group_via_hex
