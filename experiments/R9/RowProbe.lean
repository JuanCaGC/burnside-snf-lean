import SNFCert.BC.Fast
import SNFCert.BC.GroupA5
open SNFCert SNFCert.BC
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option profiler true
set_option profiler.threshold 200

-- (a) the row-by-row statement (as generated)
theorem row5 : a5E.els.map (fun b => a5E.els.idxOf (a5E.els.getD 5 1 * b)) = (a5E.tab.tab.getD 5 []) := by decide +kernel
-- (b) binding the element first
theorem row5b : (fun a => a5E.els.map (fun b => a5E.els.idxOf (a * b))) (a5E.els.getD 5 1) = (a5E.tab.tab.getD 5 []) := by decide +kernel
