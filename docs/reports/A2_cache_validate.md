# A2 — `#bc_auto`: validate before publishing to the cache; producer time-out

Branch `claude/a2-cache-validate-e1c445`. Written by Claude (AI-assisted). Labels: **MEASURED** = I ran it in this session; **READ** = established by reading code/docs only;
**PROVED** = a Lean theorem (none here: this task changes no statement); **NOT DONE** = not attempted or not verified.

## The problem (audit `GPT_audit_library.md` §1 "caché envenenada, sin ruptura lógica", §6 fix #6)
Before A2, `elabBcAuto` wrote `inPath` and then `certPath` with the producer's text *before* parsing or checking it. A bad certificate was persisted; every later
run reported `cache HIT` and failed again until the cache was deleted by hand. No false theorem (the kernel rejects it): an availability/recovery bug.
`IO.Process.output` has no time limit, so a hung producer hung elaboration.

- **MEASURED (reproduction)**: with the *old* `BCAuto.lean` (commit `dca7c8a`) the new tests fail exactly where expected: after a malicious producer returning a coherent all-zero certificate, the cache directory contained
  `C3_n2_….cert` and `.in` (tests (a) ×3, (c)); in (b) the valid cached S3 certificate was overwritten by the bad one ("the valid cached certificate was overwritten").

## What changed (only `SNFCert/Lib/BCAuto.lean`; no theorem or statement touched, no `REVIEW:` statement affected)
1. **Cache protocol.** On a miss the input is written to `<base>.<pid>-<monoNanos hex>.in.tmp`, the producer writes `<base>.<pid>-<monoNanos hex>.cert.tmp`, both in the cache directory
   (same file system). The certificate then goes through *the same path as a cache hit*: `parseCert`, then `addBcDecls` (group diagnosis, shape and `A = relationRows` pre-check, SNF-identities pre-check, kernel checks). Nothing was duplicated: validation **is** the normal back end.
   Only if it succeeds are the temporaries renamed with `IO.FS.rename` (POSIX `rename`, atomic over an existing file): `.cert` first, `.in` last (`.in` is what makes an entry visible; a crash in between gives a miss, never a wrong hit).
   On any failure (producer error, time-out, malformed certificate, pre-check or kernel rejection) the temporaries are deleted and the final cache files are not touched. The new error text ends with
   "(#bc_auto: the certificate returned by the <producer> producer was not accepted, so it was not stored: the cache was not modified.)" (and, for a malformed certificate, "… it was not stored: the cache was not modified"). A failing **cache HIT** keeps the old message ("Delete the cache files …").
   If the rename itself fails, the theorem is still produced and a warning is logged (the entry is recomputed next time).
2. **Time-out.** New option `snfCert.oracleTimeoutSec : Nat` (default **600**, `0` = no limit; the option name follows the other `snfCert.*` options, not the `bcAuto.*` example of the brief). Lean v4.35.0 has no timeout in `IO.Process.output`, but it does have `Child.tryWait`, `Child.kill`, `SpawnArgs.setsid`, `Child.pid` and `IO.sleep`, so I used the portable approach:
   spawn with `setsid := true` (own session/process group, so the kill reaches grandchildren), drain stdout/stderr in two dedicated tasks (as `IO.Process.output` does), poll `tryWait` every 25 ms; at the deadline call `Child.kill` (which is **SIGTERM** to the whole group, READ from the docstring of `Child.kill` in Lean's `Init/System/IO.lean`);
   if the child is still alive after a 2 s grace period (`killGraceMs`), run the system command `kill -KILL -- -<pid>` (best effort; Lean has no SIGKILL primitive). The error is `` `python3` did not finish within snfCert.oracleTimeoutSec = N s and was killed ``, reported like any producer failure (so in `auto` mode Python is tried after a Julia time-out). The exit-code/stderr handling of the old code is unchanged (the pinned messages in `TestBCCmd` still pass).
   The limit applies to each producer process separately; the kernel check afterwards has no limit (as before).

## Tests — `SNFCert/Lib/TestBCAutoCache.lean` (Audit lib) with fakes in `tests/golden/fake_oracle/` (`fake.py`, modes `zero`, `badD`, `sleep`, `deaf`); all MEASURED, 8.2 s total with `lake env lean`
| | test | result |
|---|---|---|
| (a) | producer returns a **coherent all-zero** certificate (valid `U·A·V = D`, `U·Uinv = 1`, … but not the model's matrix) | rejected by the `A = relationRows` pre-check; cache dir **empty** afterwards |
| (a) | producer with the right `A` but `U = V = 1`, `D = 0` | rejected (`U·A·V ≠ D`); cache dir empty |
| (a) | the zero certificate with `snfCert.precheck false` | rejected by the **kernel** ("application type mismatch" on the `hA` check); cache dir empty |
| (b) | valid S3 entry (`.cert` + `.in`, the `.in` altered so the command asks the producer again) + bad producer | rejected; `.cert` and `.in` byte-identical to before, no temporaries |
| (b) | then the real `scripts/snf_py.py` | success; entry repaired (the `.in` is the correct one); `check` mode then gives `cache HIT`; the declaration name could be reused (the failed run left no trace) |
| (c) | producer that sleeps 60 s (and starts a grandchild `sleep 300`), limit 1 s | error message pinned with `#guard_msgs`; cache dir empty; the grandchild is dead (its pid polled with `kill -0`) |
| (c) | producer that ignores SIGTERM (`signal.SIG_IGN`) | killed by the SIGKILL escalation; cache dir empty; process dead |
| (d) | real `snf_py.py`, C₃, empty cache | success; cache dir contains exactly `C3_n2_….cert` and `.in` (no `.tmp`); next `check` is a `cache HIT`; `#print axioms` = `propext, Classical.choice, Quot.sound` |
Existing golden tests: `SNFCert/Lib/TestBCCmd.lean` passes unchanged (**MEASURED**, `lake env lean`). The tests start Python (`python3`, which `scripts/ci.sh` needs anyway) at elaboration time; they need no Julia.
`SNFCert.Lib.TestBCAutoCache` is registered in the Audit lib in `lakefile.toml`. The tests write below `.lake/snfcert-a2-test/` (ignored by git), relative to the project root.

## Also measured with the REAL Julia/OSCAR producer (scratch files, not part of the repo tests)
- `#bc_auto … via julia` for C₃ with the new code (Julia now runs under `setsid`): MISS, produced in 21.7 s, accepted. **MEASURED** (one run; `snfCert.juliaProject` = `~/Groups/bc`).
- the same with `snfCert.oracleTimeoutSec 3`: `` the Julia producer failed: `julia` did not finish within snfCert.oracleTimeoutSec = 3 s and was killed ``; cache directory empty; no `snf_oracle.jl` process left. **MEASURED** (one run).

## Limits, honestly
- **NOT DONE / not claimed**: this is robustness, not a sandbox. A producer (or the fake) still runs with the user's privileges and can read/write any file; `check` mode is unchanged.
- Windows: `setsid` is a no-op there and the SIGKILL escalation uses `kill`, so on Windows only `Child.kill` (TerminateProcess analogue) is used and grandchildren may survive. **NOT TESTED** (macOS only).
- If a grandchild escapes the process group (calls `setsid` itself) it can outlive the time-out and hold the stdout pipe; after a time-out the two reader tasks are *not* joined, so elaboration continues anyway, but the reader threads would linger until the pipe closes. **READ**, not tested.
- Concurrency: unique temporary names make two simultaneous `#bc_auto` runs safe with respect to each other's temporaries; two runs publishing the same entry both rename a verified file, last one wins (both verified). **READ**, not tested with two processes.
- Stale `*.tmp` files can remain if Lean is killed (SIGKILL) in the middle of a run; they are never read. No automatic cleanup. **READ**.
- A cache **hit** that fails verification (hand-edited `.cert`) still needs the manual deletion the message asks for; I deliberately did not auto-delete files the user may have edited. (A valid `.in` + bad `.cert` pair can no longer be *created* by `#bc_auto`.)
- In `auto` mode a Julia certificate that is *returned* but rejected does not trigger the Python fallback (as before): fallback is only for producer *failures*.
- Not run: a cold full `lake build` by me; see the CI summary in the PR description.

## Docs touched
`TRUST.md` §3b (cache row, time-out sentence), `docs/guide/library/tutorial_U2.md` (step 3, option table, "Caché (A2)" paragraph, error table), `NOTES.md` (short section).
