# Task C3 — probe the `hex` Smith-normal-form libraries against our certificates (research + integration)

Read first: `CLAUDE.md`, `docs/related_work.md` §1 (what is already known; do not redo it), `SNFCert/Checker.lean`.

## Goal
Answer, with evidence: *can the Smith/Hermite libraries of the Lean FRO `hex` project serve as (a) an independent
cross-check of our results, (b) a faster checker, (c) a certificate producer inside Lean, or (d) a dependency?*
Nothing in this task may change the main build (`SNFCert/*`, `lakefile.toml`); work in an isolated scratch
project `experiments/hexprobe/` (add `experiments/hexprobe/.lake/` and `experiments/hexprobe/vendor/` to `.gitignore`).

## Facts you can rely on (verified on 2026-11-04)
* Code lives in the **dev monorepo** `https://github.com/kim-em/hex-dev` (≈ 2 GB; **do not full-clone**). Pin
  `84fc884ad040de96603af11ee93109eeace85614`. Use a partial/sparse clone, e.g.
  `git clone --filter=blob:none --no-checkout https://github.com/kim-em/hex-dev vendor/hex-dev && cd vendor/hex-dev &&
  git sparse-checkout set --no-cone /lakefile.lean /lean-toolchain /lake-manifest.json /Hex*/ /Hex*.lean && git checkout 84fc884`
  (adjust until it works; the `reports/`, `bench-results/`, `conformance*/` directories are huge and not needed).
* Libraries needed (dependency closure of `HexSmithTheory`): `HexArith HexBasic HexDeterminant HexHermite
  HexHermiteTheory HexMatrix HexMatrixTheory HexRowReduce HexRowReduceTheory HexSmith HexSmithTheory`.
* Their pin: Lean `v4.35.0-rc3` and Mathlib commit `6b7abb3c7686292736be2955bd3eb9ebf63b456a`; our main project:
  Lean `v4.35.0`, Mathlib tag `v4.35.0`. `HexArith` has C FFI (`extern_lib` in `hex-dev/lakefile.lean`, sources under
  `HexArith/ffi/`) with Lean reference bodies; the kernel never uses the C code, but the `smith` tactic runs the
  producer in the interpreter and may need it.
* Key statements: `Hex.Matrix.IsSNF`, `Hex.Matrix.SmithWitness`, `Hex.Matrix.checkSmithList`,
  `HexSmithTheory.smith_of_check`, `HexSmithTheory.SmithQuotient`, `HexSmithTheory.smith_equiv_of_checkList`,
  tactic `smith` / term `smith%`. Tests: `HexSmithTheory/Tests.lean`, `HexSmithTheory/QuickstartTests.lean`.

## Deliverables
1. **Build recipe** that works (exact commands, versions): first try with *our* toolchain/Mathlib; if that fails,
   with their pin. Record every incompatibility you hit and the minimal patch.
2. **Runs on our data**, written as Lean files inside the probe project:
   * `by smith` (or `checkSmithList`) on the matrices `A` of S₃ (10×7), S₄ (54×32), C₂×S₃ (59×42): wall-clock for
     the producer and for the kernel check; compare with `docs/reports` numbers of the main project
     (S₄ ≈ 34 s, C₂×S₃ ≈ 57 s with our dense checker).
   * Feed **Julia's certificates** (`certs/*.txt`: `U`, `Uinv`, `V`, `Vinv`, `D`) to `checkSmithList` by building a
     `SmithWitness` (`left := U`, `leftInv := Uinv`, `right := V`, `rightInv := Vinv`, `intermediate := U·A`, `diag` :=
     positive diagonal entries; Julia's diagonal may carry signs ⇒ negate the matching rows of `U`/`Uinv` columns so
     `diag_pos` holds). Time it.
   * Optionally the larger certificates `certs/s5_n2.txt`, `certs/a5_n2.txt` (and S₆ if feasible).
3. **Axioms and hygiene**: `#print axioms` on `smith_equiv_of_checkList` and on the concrete S₃ theorem obtained by
   `by smith`; re-run the grep audit (`sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`,
   `partial`) on the closure and list every hit with a one-line classification (trusted path or meta-code).
4. **Statement comparison**: in the report, put `SmithQuotient` next to our `cokerEquivFreeTorsion` and say precisely
   whether they are the same statement (`≃ₗ[ℤ]` vs `≃+`, `Fin (m - r) → ℤ` vs `Fin (freeRank …) → ℤ`, `⨁ ℤ⧸(d)` vs
   `Π ZMod |d|`, positivity/sign conventions). If both libraries can live in one project, **prove the bridge**: our
   S₃ theorem from theirs (or the reverse) — a formal cross-validation of the two specifications.
5. **Recommendation** (1 page, in `docs/reports/C3_hex_probe.md`): use as dependency / use only as cross-check /
   ignore, with the evidence; include how a user would pin it (commit, toolchain), the API-stability risk, and the
   effort to track upstream.

## Acceptance criteria
* The report exists and every claim in it is backed by a command output you actually ran (quote the commands).
* Main project untouched and `lake build` still green on your branch.
* If the build cannot be made to work within the time-box, the report documents precisely why (error messages, what
  you tried) — a clean negative result is a valid outcome.

## Stop conditions
≈ 3 h wall-clock. Do not try to make Mathlib build from source: if `lake exe cache get` fails for a pinned commit,
report it and stop that line.
