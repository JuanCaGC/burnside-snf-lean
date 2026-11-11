import SNFCert
import Lean.Util.CollectAxioms

/-! Audit every declaration imported from a project module, including generated
and private names, rather than relying on a handpicked theorem list. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_elab do
  let env ← getEnv
  let mut count : Nat := 0
  let mut bad : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if modName == `SNFCert || (`SNFCert).isPrefixOf modName then
        let axs ← Lean.collectAxioms name
        count := count + 1
        if axs.any (fun a => a != `propext && a != `Classical.choice && a != `Quot.sound) then
          bad := bad + 1
          logError m!"BAD {modName} {name}: {axs}"
  logInfo m!"ALL_PROJECT_AXIOMS declarations={count} forbidden={bad}"
  if bad != 0 then throwError "Forbidden axioms detected"
