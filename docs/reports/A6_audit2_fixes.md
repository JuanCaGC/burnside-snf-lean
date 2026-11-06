# A6 — fixes for the Codex audit, round 2 (`docs/reports/GPT_audit_round2.md`)

Each finding of the audit (an unverified output of another AI) was **reproduced first** on the unchanged code (master `75d6609`), then fixed or documented.
Machine: macOS, Lean/Mathlib as pinned. Status words: REPRODUCED = I could make the claimed behaviour happen; FIXED = code/test changed; WONTFIX = documented only.

| # | finding | reproduced? | outcome |
|---|---|---|---|
| 1 | `runProducer` deadline does not cover stdout/stderr held by a descendant | REPRODUCED: fake producer whose parent exits at once after starting `sleep 6` with inherited pipes, limit 1 s: `runProducer` returned after **6083 ms** with «finished but did not write» | FIXED |
| 2 | `experiments/downstream/run.sh`: `\|\| true` hides a failed `lake build` | REPRODUCED: with a build that fails (`lake build` of an unknown target) the script ended with `downstream: OK`; the audit's 3-line shell snippet also prints `0` | FIXED |
| 3 | `#snf_cert … target t` accepts targets that bring axioms / `sorry` | REPRODUCED: `target ((fun _ : True => Rm) injected)` → `#print axioms axTarget` = `[injected, propext, Classical.choice, Quot.sound]`; with `sorryAx` instead: `[propext, sorryAx, …]`; also through a `def` | FIXED |
| 4 | A2 publishes the producer's (mutable) file, not the validated bytes; two renames not atomic | REPRODUCED (race): fake producer writes a valid certificate, then a detached descendant overwrites it 0.3 s later (while the kernel verifies): the published `.cert` was the garbage-modified file («published .cert is not the verified one») | FIXED (bytes); non-atomicity documented (WONTFIX: it cannot be made transactional with two files) |
| 5 | pinned messages in `TestBCAutoCache.lean` do not match `BCAuto.lean` | REPRODUCED: running the file gave 3 `#guard_msgs` failures; moreover the real message contained the **timing** (`in 76 ms`), so it could never be pinned | FIXED |
| 6 | TRUST §3d cells and B4 sentence | READ + the two checkable ones MEASURED (see below) | FIXED (text) |

## 1. Deadline over the pipes (`SNFCert/Lib/BCAuto.lean`, `runProducer`)
Cause: `waitUntil` bounded the wait for the *parent*, then `outTask.get`/`errTask.get` waited for EOF without limit.
Fix: one deadline for (i) exit of the child and (ii) EOF of both pipes (`pollUntil` on `IO.hasFinished`). On expiry: `Child.kill` (only if the child has not been reaped) + `kill -TERM -- -pgid` for the whole group, then, if the child or the pipes are not finished after `killGraceMs`, `kill -KILL -- -pgid`; the error message is the unchanged «did not finish within … and was killed». Group id = pid thanks to `setsid`.
Evidence: same experiment after the fix: **1086 ms**, error = time-out, the `sleep 6` grandchild is dead. Test: `TestBCAutoCache.lean` section (c') (fake mode `orphan`; asserts error text, elapsed < 3.5 s, grandchild dead). The old `sleep`/`deaf` tests still pass.
Remaining limit (documented in the docstring and TRUST): a descendant that leaves the process group (`setsid`/`setpgid`) while holding the pipes survives SIGKILL; we stop waiting after one more grace period and report the time-out; those reader threads are leaked.

## 2. Downstream gate (`experiments/downstream/run.sh`)
Fix: `lake build > "$LOG"; rc=$?` under `set +e`, then filter the log for display. New `experiments/downstream/test_gate.sh` appends a deliberately false `example` to `Downstream/Snf.lean` (restored by a `trap`), runs `run.sh` and requires a non-zero exit, no `downstream: OK`, and the error from `Snf.lean`. Result: `run.sh` exit 1 on the broken consumer; `test_gate: OK`. Both run in `scripts/ci.sh` (new gate «downstream gate negative test», ≈ 10 s).
The audit does not claim past runs of the gate failed, and I have no evidence they did; the historical «OK» of `A4_downstream.md` stands as «the build passed at that time» only for runs where the log shows `Build completed`.

## 3. Axioms in targets (`SNFCert/Cert/Cmd.lean`, `checkTargetAxioms`)
After a target elaborates (list or matrix branch) every constant of the term goes through `Lean.collectAxioms`; anything outside `propext`, `Classical.choice`, `Quot.sound` is an error naming the axioms. Always on, independent of `snfCert.precheck`. It is **elaborator code, not a kernel check** — `#print axioms` stays the ground truth (TRUST says so).
Tests (all pass): `tests/lean/A6TargetAxiom.lean` (outside `SNFCert/`, because the CI token gate forbids `axiom` declarations below it; run by a new CI gate «target-axiom test»): direct user axiom, user axiom via `def`, with `precheck false`; `TestTarget.lean` §5: `sorryAx` inline, via `def`, fully `sorryAx` target, `sorryAx` `Matrix (Fin 0) (Fin 3) ℤ` (the audit's 0×n case), `precheck false`, nothing declared afterwards (`Unknown identifier`), and a control that is accepted with standard axioms. (`sorryAx _ false` is spelled out because the CI token gate forbids the word `sorry` in code.)
Not done: a target that smuggles a non-axiom unsound thing (`opaque`, `implemented_by`, `unsafe`) — those cannot produce a false kernel-checked proposition; the audit asked only about axioms.

## 4. Publication of validated bytes
`BCAuto.lean`: after pre-check + kernel accept, Lean writes `certText` (the parsed, verified text) and `input` to fresh `<tmp>.pub` files and renames those; the producer's temporaries are deleted. Order `.cert` then `.in` as before. **Non-atomicity** of the two renames is stated in the docstring, in TRUST §3b/§3d and here: a failure of the second rename leaves a new `.cert` next to the old/missing `.in`; the entry is then invisible (a hit needs `.in` == input) and any certificate is re-verified on every use, so the failure mode is availability only. Orphaned `*.tmp`/`*.pub` files after a crash are never consulted, and there is no automatic cleanup (unchanged). Concurrency between two *writers* was not tested (the audit also did not).
Evidence: test section (e) (fake mode `tamper`): before the fix it fails, after it passes. I confirmed the test is not vacuous by temporarily reverting the publish code (test failed), then restoring it.

## 5. Pinned messages
The failure message now reads `(#bc_auto: the certificate came from cache MISS, produced by python → <cert path>; it was not accepted, so it was not stored: the cache was not modified.)`. The elapsed time was removed from that message (kept in the success info message, which the tests drop) so that it is deterministic; tests updated. `TestBCAutoCache.lean` was not run by any gate before (not imported by `SNFCert.lean`): `scripts/ci.sh` now runs it («bc_auto producer/cache tests», ≈ 11 s).

## 6. Documentation corrections
TRUST.md: §3b cache row + time-out paragraph; §3c `precheck` (MEASURED: with `precheck false` a list target whose entries cannot be evaluated is still rejected with «cannot determine the shape of the target list (evaluation failed)», i.e. the evaluation is not skipped) + axiom policy; §3d rows `target` (c), `#bc_auto` (b)/(c) (byte comparison of `.in` is IO code, not the kernel; time-limit exception; non-transactional cache), generic API (the theorem has no `n ≥ 1` hypothesis; only its reading as the paper's `BC_n(G)` is restricted), instances (completeness no longer a debt after B3/B4: the instance theorems just do not use it), «across all rows» (iv) about targets; §4 gap 1 rewritten as «proved in general since B3/B4», with what remains.
`docs/reports/L6_target_matrix.md`: the sentence recommending `precheck false` for heavy targets is corrected + addendum. `docs/reports/B4_subgroups.md` item 4: the *set of index lists* depends on the enumeration (audit's C₃ example `[[0],[0,1,2]]` vs `[[0,1,2],[2]]` — I did not recompute it, it is a direct consequence of indices naming different elements); what is independent is the set of represented subgroups up to index transport.
Not changed (read, agree, nothing to do): audit items marked READ about B1–B4/L6 mathematics; the degree-0 convention gap (already open); B1's redundant `Sym.gen_of_generates`.

## Not done
* Concurrent writers / orphan `*.tmp` creation after a hard kill were not exercised (as in the audit).
* No existing theorem statement was changed; `Certificate.check/sound` etc. untouched.
