# C3 — probing the `hex` Smith-normal-form libraries against our certificates

Branch `claude/determined-allen-ooyf7m`. Date of the runs: 2026-11-04. Everything lives in the isolated scratch
project `experiments/hexprobe/` (main build files untouched; see §7). Every number below comes from a command quoted in
the text or from a log under `experiments/hexprobe/logs/`. Machine: 4 cores, 15 GB RAM (cgroup kills at ≈ 8 GB RSS, see §2).

## 0. Bottom line (one paragraph)
**hex builds unmodified on our toolchain (Lean 4.35.0, Mathlib `v4.35.0`)**, its upstream tests pass, its `smith` tactic
and its list checker `checkSmithList` accept our S₃, S₄, C₂×S₃, A₅, D₅, D₇ certificates, `#print axioms` shows only
`propext, Classical.choice, Quot.sound`, and I **proved in Lean** (`HexProbe/Bridge/*.lean`) that hex's `SmithQuotient`
implies our Theorem-2 target type (full-rank case) and re-derived our `S3_group`, `S4_group`, `C2S3_group` from hex's
`by smith`. Its kernel check is ≈ 3.3× faster than our *current* dense checker on the same machine, but it is dense too, so it
does not scale to S₅/S₆ either. **Recommendation: use as an independent cross-check (done, vendored, pinned), do not make it a
dependency of the main build.** Details and caveats below.

## 1. Build recipe (works, exact)
```bash
bash scripts/cloud_bootstrap.sh                      # OK: elan + Mathlib cache + smoke build (2m36s here)
mkdir -p experiments/hexprobe/vendor && cd experiments/hexprobe/vendor
git clone --filter=blob:none --no-checkout https://github.com/kim-em/hex-dev hex-dev     # 6 s
cd hex-dev && git sparse-checkout set --no-cone /lakefile.lean /lean-toolchain /lake-manifest.json /libraries.yml /LICENSE \
  /HexArith/ /HexArith.lean /HexArithNative.lean /HexBasic/ /HexBasic.lean /HexDeterminant/ /HexDeterminant.lean \
  /HexHermite/ /HexHermite.lean /HexHermiteTheory/ /HexHermiteTheory.lean /HexMatrix/ /HexMatrix.lean \
  /HexMatrixTheory/ /HexMatrixTheory.lean /HexRowReduce/ /HexRowReduce.lean /HexRowReduceTheory/ /HexRowReduceTheory.lean \
  /HexSmith/ /HexSmith.lean /HexSmithTheory/ /HexSmithTheory.lean
git checkout 84fc884ad040de96603af11ee93109eeace85614      # 31 MB working tree
cd ../.. && lake build HexSmithTheory HexSmithTheoryTests   # in experiments/hexprobe
```
`experiments/hexprobe/`: `lean-toolchain` = ours (`v4.35.0`), `lake-manifest.json` = copy of the main one,
`.lake/packages` = symlink to the main project's packages (shares the Mathlib build; read-only use), `lakefile.lean` =
custom (below). The first try was **with our toolchain and Mathlib, and it worked, so I never needed their pin**
(`v4.35.0-rc3` / Mathlib `6b7abb3c`; **not tested**).

Incompatibilities / patches, in the order I hit them:
1. **Upstream `lakefile.lean` cannot be used as is**: it `require`s `verso`, `NautyFFI`, `lean-bench`, `TauCeti` and Mathlib `6b7abb3c`
   (plus every other library of the monorepo). *Patch:* own `lakefile.lean` declaring only the 11 libraries of the closure with `srcDir := "vendor/hex-dev"`.
   Upstream sets `doc.verso := true`; I left it off (no effect on kernel terms; docstrings only).
2. First build of the closure with a plain `lean_lib` per library: **success, 2649 jobs, 2m25s, 0 warnings, no source patch.**
3. Upstream tests `HexSmithTheory.Tests` then **crashed**:
   `libc++abi: terminating due to uncaught exception of type lean::exception: Could not find native implementation of external declaration 'HexArith.Int.exactDiv' (symbols 'lp_hexprobe_HexArith_Int_exactDiv___boxed' or …)`.
   The `smith` tactic runs the producer in the interpreter; this needs `precompileModules := true` on `HexArith`, `HexHermite`, `HexSmith`
   and the extra library `HexArithNative` (roots/globs/`moreLinkObjs` = C objects `wide_arith.c`, `extended_gcd.c`, `-lgmp`).
   *Patch:* copied those stanzas from upstream's lakefile (needs `cc` and `libgmp`; both present). My sparse-checkout also first missed
   `/HexArithNative.lean` (error: `no such file … HexArithNative.lean`).
4. Lake warned `manifest out of date: git url of dependency 'mathlib' changed` because I wrote `…mathlib4.git`; dropping `.git` fixed it.
5. After this: **upstream `HexSmithTheory.Tests`, `QuickstartTests`, `LintTests` all build** (`Build completed successfully (3111 jobs)`,
   including their `#guard_msgs … #print axioms` checks and negative tests).
6. Usage constraint: the `smith` tactic must run under `lake build` (plugin dynlibs are passed by Lake). `lake env lean file.lean`
   dies with the same "Could not find native implementation" error (observed on my first `smith` run). The list checker via
   `decide +kernel` does not need the native libs and runs fine with `lake env lean`.
7. Name collisions if both libraries are imported and opened: `rowSpan` is defined in both `SNFCert` and `HexSmithTheory`
   (`ambiguous term` error). Bridge files therefore do not `open HexSmithTheory`.

## 2. Runs on our data
Data: `scripts/gen_hexdata.py` (UNTRUSTED helper) reads `SNFCert/Data/*.lean` (S₃, S₄, C₂×S₃) and `certs/*.txt` (A₅, D₅, D₇, S₅) and writes
`HexProbe/Data/N.lean` with `rows` (= A) and a `Hex.Matrix.SmithWitness` (`left:=U, leftInv:=Uinv, right:=V, rightInv:=Vinv,
intermediate:=U·A, diag:=positive diagonal`). **No sign flips were needed**: in all certificates the diagonal of Julia's `D` is already
positive, nonzero entries come first, chain holds, and **all have full column rank (free part = 0)**.

(a) hex's list checker on **Julia's certificates**, kernel (`theorem N_hexCheck : checkSmithList … = true := by decide +kernel`,
`scripts/run_checks.sh`, wall = whole `lake env lean` incl. ≈ 4 s Mathlib import; "kernel" = Lean's `type checking took`):

| cert | A | wall | kernel | outcome |
|---|---|---|---|---|
| S₃ | 10×7 | 4.6 s | 0.41 s | accepted |
| D₅ | 26×16 | 6.9 s | 3.3 s | accepted |
| A₅ | 45×26 | 29.0 s | 25.3 s | accepted |
| S₄ | 54×32 | 42.7 s | 38.1 s | accepted |
| D₇ | 50×29 | 41.4 s | 36.6 s | accepted |
| C₂×S₃ | 59×42 | 64.5 s | 60.4 s | accepted |
| S₅ | 142×68 | **OOM-killed (exit 137) after 128 s**, see §2.1 | – | not checked |
| S₆ | 591×259 | **not attempted** (2.2 MB data, dense checker) | | |

`#print axioms N_hexCheck` = `[propext]`; `#print axioms N_isSNF` (hex's `IsSNF` of the decoded witness, via `smith_of_check`) =
`[propext, Classical.choice, Quot.sound]` (logs `logs/check_*.log`). Peak memory of the C₂×S₃ kernel check ≈ 8.4 GB (observed with `ps`, 54 % of 15 GB).

(b) hex's **`by smith`** (producer + kernel check) on the literal matrix `!![…]` (`HexProbe/Smith/N.lean`, `scripts/run_smith.sh`, via `lake build`):

| cert | wall (lake build of the file) | tactic execution (literal recognition + producer + untrusted recheck) | kernel | result |
|---|---|---|---|---|
| S₃ | 14.0 s (incl. rebuilding deps) | 7 ms | 0.40 s | `Nonempty (SmithQuotient A 7 ![1,1,1,1,1,1,2])` |
| S₄ | 52.5 s | 70 ms | 38.8 s | rank 32, factors `1^29,2^3` |
| C₂×S₃ | 76.1 s | 202 ms | 61.5 s | rank 42, factors `1^36,2^5,4` |

The tactic only succeeds if the stated factors equal the producer's, so hex's producer **independently reproduces the invariant factors
Julia found** (for S₃, S₄, C₂×S₃; additionally proved against our `D` in `*_diag_eq`, §4). The producer is negligible (≤ 0.2 s): all cost is the kernel.
`#print axioms S3_smith` = `[propext, Classical.choice, Quot.sound]` (same for S₄, C₂×S₃).

(c) Comparison with **our dense checker on the same machine** (`experiments/hexprobe/compare/our_*.lean`, the conjuncts of `Certificate.check`
as separate `decide +kernel`, cumulative `type checking` from the profiler, `logs/our_checker.txt`):
S₄ **128 s** (U·A·V 58 s, U·Uinv 59 s, V·Vinv 10 s) vs hex **38 s**; C₂×S₃ **204 s** vs hex **60 s** ⇒ **hex ≈ 3.3× faster** here.
The `CLAUDE.md` figures (34 s / 57 s) were obtained on another machine; on this container the whole `SNFCert/Instances.lean` takes 131.8 s and
`InstancesC2S3.lean` 215.5 s (`scripts/timeit.py`). So only same-machine ratios are meaningful. Likely reasons (read from the source, **not isolated by an experiment**): it takes `intermediate = U·A` as data (two
products instead of a triple) and checks products on row-lists with `Nat`-indexed loops instead of `Matrix` over `Fin`. It is **not** sparse
(`Lists.product` recomputes `column j b` for every `(i,j)`), so it is also cubic: sparse checking (task C1) is still the way to reach S₅/S₆.

### 2.1 S₅
* Building the data module `HexProbe/Data/S5.lean` (142×142 list literals) first failed with `error: HexProbe/Data/S5.lean:156:4: maximum recursion depth has been reached`
  (`logs/build_data_S5_attempt1_maxrecdepth.log`); with `set_option maxRecDepth 100000` it elaborates in 424 s (`logs/build_data_S5.txt`).
* `lake env lean HexProbe/Check/S5.lean` (dense `checkSmithList` via `decide +kernel`, `timeout 900`) was **killed by the container's memory limit after 128 s** (`S5 rc=137 wall=128s`,
  `logs/check_wall.txt`; the C₂×S₃ check already needs ≈ 8.4 GB). So hex's dense list checker **cannot check S₅ here** either; no timing, no axioms for S₅. S₆ (591×259) not attempted for the same reason.
* Consequence: for S₅/S₆ a sparse checker (task C1) is required whichever library is used; hex's kernel check is a constant-factor (≈ 3.3×) improvement only.
  Note also that only the S₅ data file was regenerated with `maxRecDepth`; the generator now emits it for all, so re-running `gen_hexdata.py` rewrites (and rebuilds) the other data files.

## 3. Axioms and hygiene
`#print axioms` (`HexProbe/Axioms.lean`, output saved in `logs/axioms.txt`):

| theorem | axioms |
|---|---|
| `HexSmithTheory.smith_of_check`, `smith_of_checkList`, `smith_equiv_of_checkList`, `Checked.quotient`, `Hex.Matrix.snfCert_sound` | `propext, Classical.choice, Quot.sound` |
| `Hex.Matrix.checkSmithList` (the checker itself) | `propext` |
| `S3_smith` (by `smith`), `HexProbe.hexToFreeTorsion`, `HexProbe.S3_group_via_hex` | `propext, Classical.choice, Quot.sound` |

No `sorryAx`, no `Lean.ofReduceBool` anywhere. Grep audit (`python3 -I scripts/audit_closure.py > logs/audit.txt`) on the **import closure of
`HexSmithTheory`** (111 vendored modules, 43 183 lines in 11 libraries; comment tails after `--` ignored):

| pattern | hits | classification |
|---|---|---|
| `sorry` | 0 | – |
| `native_decide` | 1 | `HexArith/Nat/Prime.lean:701`, inside a docstring ("…without `Mathlib`, `native_decide`") — not code |
| `axiom` | 0 | – |
| `unsafe`, `opaque`, `ofReduceBool`, `set_option debug` | 0 | – |
| `implemented_by` | **2** | `HexBasic/Kernel.lean:114,146`: `iterUp`, `fuelRec`: compiled form (`iterUpImpl`/`fuelRecImpl`) differs from the kernel-reduced `Nat.rec` body; the body is proved equal to a `foldl` (`iterUp_eq_foldl`) but `implemented_by` itself is not proved. Affects only compiled/interpreted code (producer), **not** the kernel check. *Correction to `docs/related_work.md`, which says 0.* |
| `@[extern]` | 10, all in `HexArith` | C FFI (`lean_hex_nat_extended_gcd`, `lean_int_div_exact`, `lean_hex_uint64_*`, `lean_hex_mont_*`): runtime only, each has a Lean reference body; the kernel uses the body. The producer (interpreted via `smith`) does call the C code: untrusted by construction since the certificate is rechecked in the kernel. |
| `partial` | 4 real | `HexMatrixTheory/Literal.lean:246,270,390`, `HexSmithTheory/Tactic.lean:64`: tactic meta-code (literal recognition) — untrusted path (output is rechecked). 5 further matches are the English word "partial" in docstrings. |

## 4. Statement comparison and bridge (all proved, no `sorry`)
| | ours (`SNFCert.cokerEquivFreeTorsion`) | hex (`HexSmithTheory.SmithQuotient A r d`) |
|---|---|---|
| source module | `Coker A = (Fin n → ℤ) ⧸ rowSpan A`, `rowSpan A = LinearMap.range A.vecMulLinear` | `(Fin m → ℤ) ⧸ Submodule.span ℤ (Set.range A)` (hex's `m` = our `n` columns) |
| equivalence | `≃+` (additive) | `≃ₗ[ℤ]` |
| free part | `Fin (freeRank (diagEntry D)) → ℤ`, `freeRank` = number of zero entries of the diagonal vector `Fin n → ℤ` | `Fin (m - r) → ℤ` |
| torsion part | `Π i : Fin (torsionInvariants d).length, ZMod ((torsionInvariants d).get i)`; list = `|dⱼ|` with `|dⱼ| > 1` only | `⨁ i : Fin r, ℤ ⧸ Ideal.span {d i}`; all `r` factors, unit ones give trivial summands |
| sign / chain | arbitrary signs allowed (`natAbs`); no chain needed | `d i > 0` and chain are fields of `SmithResult`, not of `SmithQuotient` itself |
| hypotheses | `U*A*V = D`, `IsUnit U.det`, `IsUnit V.det`, `D` diagonal | `IsSNF`: `left*leftInv = 1`, `right*rightInv = 1`, `left*A*right = diagMatrix`, positive diag, chain, rank ≤ n, m |

**They are the same statement up to presentation**, not syntactically. The differences are exactly: (1) `≃+` vs `≃ₗ[ℤ]` (equivalent for ℤ-modules via
`AddEquiv.toIntLinearEquiv`; I only used the direction hex ⟹ ours); (2) `∏ ZMod |dᵢ|` over non-units (ours) vs `⨁ ℤ/(dᵢ)` over all factors (hex);
(3) `m − r` vs `#zeros` (equal when exactly `r` diagonal entries are nonzero); (4) unimodularity by determinant (ours, via `isUnit_det_of_right_inverse`) vs one-sided inverse (hex).

**Proved bridge** (`HexProbe/Bridge/Generic.lean`; case `rank = n`, which is every certificate we have):
* `rowSpan_eq_span : rowSpan A = Submodule.span ℤ (Set.range A)` (via `range_vecMulLinear`),
* `hexToPi : SmithQuotient A n d → Coker A ≃+ Π j, ZMod (d j).natAbs`, `hexToFreeTorsion : SmithQuotient A n d → Coker A ≃+ (Fin (freeRank d) → ℤ) × Π i : Fin (torsionInvariants d).length, ZMod ((torsionInvariants d).get i)`
  — **exactly our Theorem-2 target type with `diagEntry D := d`**; `hex_equiv_free_prod_torsion` mirrors `coker_equiv_free_prod_torsion`.
* Per instance (`HexProbe/Bridge/{S3,S4,C2xS3}.lean`): kernel-checked `N_rows_eq : HexProbe.Data.N.rows = SNFCert.Data.N.A`, `N_matrix_eq : (literal given to smith) = toMat … Data.N.A`,
  `N_diag_eq : diagEntry (toMat … Data.N.D) = (hex's factor vector)` (so Julia's D and hex's producer agree, formally), and
  `N_group_via_hex` with **statement identical to our `S3_group` / `S4_group` / `C2S3_group`**, proved from hex's `by smith` through the bridge;
  `#print axioms` of both versions = `[propext, Classical.choice, Quot.sound]`. Build: `lake build HexProbe.Bridge.S3 HexProbe.Bridge.S4 HexProbe.Bridge.C2xS3` — `Build completed successfully (9513 jobs)`.

Not done: the case `r < n` (rank-deficient, free part ≠ 0) — the reindexing `Fin n ≃ Fin r ⊕ Fin (n−r)` of a dependent product is the missing work; the converse
direction (ours ⟹ hex); the S₅/A₅/D₅/D₇ group theorems. This formal cross-validation shows the two *specifications* agree on these matrices; it does **not**
touch the real gap (A being the relation matrix of `BC_n(G)`), which neither library addresses.

## 5. Recommendation
**Use hex as an independent cross-check; do not depend on it from the main build; ignore its tactic for the thesis pipeline.**
* *Evidence for cross-check:* builds on our exact toolchain with a 73-line lakefile (`experiments/hexprobe/lakefile.lean`) and no source patch; upstream tests pass; kernel-only trust path
  (`decide +kernel`, axioms standard); its producer re-derives our invariant factors; the bridge above formally ties its specification to ours.
  Reading the two statements (`IsSNF`, `SmithQuotient`) plus the closure audit is the whole trust base; the author (mostly an AI-agent workflow) does not matter.
* *Against dependency:* unreleased (`libraries.yml` at the pin: `done_through` 4 and 7 for the Smith libraries; the "34 open issues" figure is from the earlier source review in `docs/related_work.md`, not re-checked), its own lakefile `require`s 4 unrelated git packages (verso, NautyFFI, lean-bench, TauCeti)
  (we sidestep via vendoring), needs a C compiler + `libgmp` + precompiled plugins just for the tactic, `smith` works only on closed literal `!![…]`
  matrices and only under `lake build`, name collisions (`rowSpan`), memory ≈ 8.4 GB for a 59×42 kernel check, and the checker is dense (no S₅/S₆).
* *Worth borrowing:* the `intermediate = U·A` trick and list-based product checking (hex's whole checker is ≈ 3.3× faster than ours here; which part causes it is untested); sparse checking (C1) remains necessary.
* *How to pin:* commit `84fc884ad040de96603af11ee93109eeace85614` of `kim-em/hex-dev`, sparse-checkout recipe of §1, Lean `v4.35.0` (works), Mathlib `v4.35.0` (works);
  untested: their own pin `v4.35.0-rc3` + Mathlib `6b7abb3c`.
* *API-stability / tracking effort:* low for a pinned vendored snapshot (zero), unbounded if tracking `master`: the repo is active, the Smith libraries are not in any release
  (`v0.10.0` has none), and the monorepo is ≈ 2 GB. A re-sync costs ≈ 3 min of build plus fixing the 2–3 statement names used by `HexProbe/Bridge/Generic.lean`
  (`SmithQuotient`, `smith_of_check`/`smith` tactic); `lake build HexProbe` is the regression test.

## 6. Dead ends / unverified
* Upstream's own lakefile was not built; the C objects were only built through my reproduction (worked).
* Their pin (rc3 + Mathlib `6b7abb3c`) not tried (not needed).
* S₆ not attempted; S₅ see §2.1. Timings are single runs (no repetitions); the S₄ Julia-cert check measured 33.9 s in a first run and 38.1 s in the logged one.
* `smith` "tactic execution" figures include the untrusted recheck inside the tactic; I did not separate producer from recheck.
* My first run of the whole main `lake build` was **OOM-killed** (`Lean exited with code 137` while building `SNFCert.InstancesC2S3` in parallel with other jobs, cgroup limit ≈ 8 GB);
  re-running `lake build` alone succeeded (`Build completed successfully (9056 jobs)`). This is a property of the existing main project in this container, not caused by this branch.

## 7. Files and hygiene
`experiments/hexprobe/{lakefile.lean,lean-toolchain,lake-manifest.json,HexProbe/**,scripts/**,compare/**,logs/**}`, this report, `.gitignore` (`/experiments/*/vendor/` added).
Not committed: `experiments/hexprobe/vendor/` and `.lake/`. `SNFCert/*`, `lakefile.toml`, `lake-manifest.json` of the main project are unchanged (`git diff master --stat -- SNFCert lakefile.toml lake-manifest.json` is empty).
Reproduce all: `cd experiments/hexprobe && python3 -I scripts/gen_hexdata.py S3 S4 C2xS3 A5 D5 D7 && bash scripts/run_checks.sh S3 S4 C2xS3 A5 D5 D7 && bash scripts/run_smith.sh S3 S4 C2xS3 && lake build HexProbe.Bridge.S3 HexProbe.Bridge.S4 HexProbe.Bridge.C2xS3`.
