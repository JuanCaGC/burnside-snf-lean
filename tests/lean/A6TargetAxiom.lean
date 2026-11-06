import SNFCert.Cert.Cmd

/-!
# A6 (audit 2, finding 3): `#snf_cert … target t` refuses a target that depends on a USER-declared axiom

Lives outside `SNFCert/` because the CI token gate (`scripts/ci.sh`, `forbidden`) rejects `axiom` declarations below `SNFCert/`.
Run by `scripts/ci.sh` (`lake env lean tests/lean/A6TargetAxiom.lean`).  Before A6, `axTarget` was accepted and
`#print axioms axTarget` listed `injected`.  The `sorryAx` cases are in `SNFCert/Cert/TestTarget.lean` §5.
-/

set_option linter.style.longLine false
open SNFCert

def Rm : Matrix (Fin 2) (Fin 3) ℤ := !![2, -6, -2; 0, 6, 0]
axiom injected : True
/-- A matrix equal to `Rm` whose definition depends on the extra axiom `injected`. -/
def RmAx : Matrix (Fin 2) (Fin 3) ℤ := (fun (_ : True) => Rm) injected

/-- error: #snf_cert: the target term depends on the axiom(s) [`injected`]; a target may only use propext, Classical.choice and Quot.sound (a target with a hole or an extra axiom would put it into the theorem) -/
#guard_msgs in
#snf_cert "SNFCert/Cert/testdata/target_rect.txt" target ((fun (_ : True) => Rm) injected) as axTarget
/-- error: #snf_cert: the target term depends on the axiom(s) [`injected`]; a target may only use propext, Classical.choice and Quot.sound (a target with a hole or an extra axiom would put it into the theorem) -/
#guard_msgs in
#snf_cert "SNFCert/Cert/testdata/target_rect.txt" dense target RmAx as axTarget_def
set_option snfCert.precheck false in
/-- error: #snf_cert: the target term depends on the axiom(s) [`injected`]; a target may only use propext, Classical.choice and Quot.sound (a target with a hole or an extra axiom would put it into the theorem) -/
#guard_msgs in
#snf_cert "SNFCert/Cert/testdata/target_rect.txt" target RmAx as axTarget_nopre
/-- error: Unknown identifier `axTarget` -/
#guard_msgs in
#check axTarget
-- the control with the same file and a standard target is accepted
/-- info: #snf_cert: okTarget : 2×3, free rank 1, torsion [2, 6] (matrix checked against the target) -/
#guard_msgs in
#snf_cert "SNFCert/Cert/testdata/target_rect.txt" target Rm as okTarget
