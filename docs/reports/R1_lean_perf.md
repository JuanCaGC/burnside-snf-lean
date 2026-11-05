# R1 — Lean side: where do build time and memory go, and what can safely be made faster?

Branch `claude/dazzling-bell-jx2yh6` (written by Claude, AI-assisted; everything is to be reviewed by the student).
Brief: `tasks/R1_lean_perf.md`, rules: `tasks/R0_common.md`. Machine: cloud container, 4 cores, 15 GB RAM, Lean 4.35.0, Mathlib `v4.35.0`,
warm Mathlib cache (`scripts/cloud_bootstrap.sh`). Labels: **MEASURED** (a command I ran, quoted), **PROVED** (Lean build green), **READ** (from an
earlier report), **CONJECTURE** (extrapolation or reasoning, not tested).

## 0. Summary (10 lines)
1. **MEASURED** — baseline, one module at a time from a clean `.lake/build`: 40 modules, **1198 s** summed, floor ≈ 10–12 s per module (the Mathlib import). Three families dominate:
   S₄ stage 247 s, the two legacy dense instance files 115 s + 177 s, the dense data files 37 s + 56 s.
2. **MEASURED** — the "8–12 GB" figures are mostly *shared, file-backed* pages (the memory-mapped Mathlib `.olean`s, ≈ 6.8 GB, identical in every `lean` process, reclaimable). The *private* memory of the old dense modules was
   **5.1 GB** (`Instances`) and **7.8 GB** (`InstancesC2S3`); of the S₄ stage **1.8–2.3 GB**. Two dense modules plus the stage in parallel (≈ 15 GB private) is what killed earlier full builds.
3. **IMPLEMENTED, PROVED (build green)** — `S3_check`, `S4_check`, `C2S3_check` (and so `S*_group`) are now proved *from the sparse certificates* plus a cheap list-equality "dense data = dense view of sparse data".
   `Instances` 115.6 → 16–20 s, `InstancesC2S3` 177.4 → 19–23 s, private memory 5.1/7.8 → 1.4/1.7 GB. All statements are textually unchanged.
4. **IMPLEMENTED** — the dense data exporter writes negative entries as `Int.negSucc k`: `Data.Snf` 36.7 → 18.5 s, `Data.C2S3` 55.7 → 22.4 s. Finding: ~⅔ of the time was the `.ilean` file lake writes, not the kernel.
5. **IMPLEMENTED** — the S₄ stage generator has a `split` mode: 6 independent generated parts + a glue module with the *same 246 theorem statements* (checked line by line). `lake build SNFCert.BC.Stage.S4`: 247 s → **136 s** wall on 4 cores (CPU 283 s).
6. **MEASURED** — a clean default `lake build` now passes **inside an 8 GB memory cgroup** (`failcnt 0`): 235 s wall, peak private memory 3.95 GB. Nothing needs to be serialised by hand any more.
7. **MEASURED** — inside the S₄ stage the kernel is 86 % of the time (single-threaded; no parallelism inside one `lean`). By phase: subgroup rounds 36 %, chunk theorems 35 %, `dropTrivialRows` 23 %.
   Evaluated, *not* implemented (they touch `GTab` or need a proof): tree-shaped multiplication table (**2.0×** on the biggest block), hash-bucket dedup (**3.1×** on S₄, equality only tested), smaller theorems (one piece is **2.4×** slower than the same work staged).
8. **CONJECTURE** (power-law fit through two data points) — `BC_2(A₅)` from the definition: 209 symbols, 2939 rows; ≈ **1–1.5 h** of kernel time with the current functions (≈ 30 min in the subgroup rounds, 25 min in dedup); `BC_2(S₅)` (749 symbols, 15 040 rows) ≈ **a day**; the quadratic dedup and the O(|G|²) closure steps are what scale badly.
9. Axioms audit: `#print axioms` of `S3_group`, `S4_group`, `C2S3_group`, `BC2_*`, … list only `propext, Classical.choice, Quot.sound` (the four `[propext]`-only entries are the ones C1/C7 already reported). `run_symbol_tests.sh` 5/5 OK, `check_cokernels.sh` 8/8 OK.
10. Not done: the model functions (`GTab.mul`, `dropTrivialRows`, …) are **unchanged**; no faster table / dedup is in the build. See §7 for what I could not verify.

All raw data: `docs/reports/R1_data/` (TSV profiles, profiler outputs, axioms listings, symbol counts). New scripts: `scripts/profile_build.py`, `scripts/memprof.py`, `scripts/count_symbols.py`.

---

## 1. Profile of the whole build, one module at a time

Command (clean project build, Mathlib cache kept; the script builds the modules of `SNFCert.lean` in topological order, one `lake build <Module>` at a time, and records wall time and the peak RSS of the largest process):

```
python3 scripts/profile_build.py docs/reports/R1_data/build_profile_clean.tsv --clean
```
(The run was interrupted once by my own edit of a source file while it was running; I discarded the contaminated part, restored the sources and resumed with the module list — `build_profile_clean.tsv` + `build_profile_clean_part2.tsv`. The 5 modules before the interruption were built from unchanged sources.)

**MEASURED, baseline (master sources), top 20 of 40 modules; total = 1197.8 s sequential:**

| # | module | wall (s) | peak RSS (GB) |
|---|---|---|---|
| 1 | `SNFCert.BC.Stage.S4` | 247.4 | 8.49 |
| 2 | `SNFCert.InstancesC2S3` | 177.4 | 11.78 |
| 3 | `SNFCert.Instances` | 115.6 | 11.28 |
| 4 | `SNFCert.Data.C2S3` | 55.7 | 7.25 |
| 5 | `SNFCert.BC.Stage.C2xS3` | 49.1 | 7.23 |
| 6 | `SNFCert.SparseInstances` | 46.6 | 7.89 |
| 7 | `SNFCert.Data.Sparse.S6` | 41.1 | 7.07 |
| 8 | `SNFCert.Data.Snf` | 36.7 | 7.18 |
| 9 | `SNFCert.Data.Sparse.BCModelS4` | 26.8 | 6.92 |
| 10 | `SNFCert.BC.Tests` | 20.9 | 7.07 |
| 11 | `SNFCert.BC.BC2S3` | 20.6 | 7.25 |
| 12 | `SNFCert.Data.Sparse.BCModelC2xS3` | 16.7 | 6.78 |
| 13 | `SNFCert.Sparse.Defs` | 16.5 | 6.7 |
| 14 | `SNFCert.Data.Sparse.S5` | 16.3 | 6.78 |
| 15 | `SNFCert.BC.BC2S4` | 16.3 | 6.99 |
| 16 | `SNFCert.BC.GroupsS4C2S3` | 15.2 | 6.82 |
| 17 | `SNFCert.NegativeTests` | 15.0 | 6.87 |
| 18 | `SNFCert.Data.Sparse.C2xS3` | 13.4 | 6.74 |
| 19 | `SNFCert.Data.Sparse.D7` | 13.2 | 6.74 |
| 20 | `SNFCert.Data.Sparse.S4` | 13.0 | 6.74 |

Most other modules take 10–13 s: that is the cost of importing Mathlib (`python3 scripts/memprof.py … lake env lean` on a file with only `import Mathlib`: 5.7 s plus lake's own overhead). So ≈ 40 × 10 s = 400 s of the 1198 s are fixed costs per module; **splitting a module into k parts costs ≈ (k−1) × 10 s of extra CPU** (relevant for §6).

**Absolute numbers differ from earlier reports** (C7: S₄ stage 350 s, `Instances` 158 s, `InstancesC2S3` 251 s): this container was ≈ 30 % faster than C7's. Compare ratios, not seconds, across reports.

### 1.1 Peak RSS is not "memory you need"
`ru_maxrss` counts the memory-mapped Mathlib `.olean` pages (≈ 6.8 GB, file-backed, shared between all `lean` processes, evictable). I wrote `scripts/memprof.py`, which samples `/proc/<pid>/status` of the whole process tree and reports `RssAnon` (private heap) separately.
**MEASURED** (`python3 scripts/memprof.py 900 lake env lean <copy of the master file>`):

| module (master sources) | wall | peak RSS | **private (RssAnon)** | file-backed |
|---|---|---|---|---|
| `Instances` | 115.6 s | 12.14 GB | **5.12 GB** | 7.02 GB |
| `InstancesC2S3` | 171.2 s | 12.50 GB | **7.82 GB** | 7.03 GB |
| `Stage/S4` (profiler run) | 200–216 s | 8.6–9.1 GB | **1.8–2.3 GB** | 6.81 GB |
| a trivial module | ≈ 10 s | 7.3 GB | 0.5 GB | 6.8 GB |

**Which modules must not run in parallel (baseline):** `Instances` + `InstancesC2S3` (≈ 13 GB private together, with the shared ≈ 7 GB ≈ 20 GB > 15 GB), and either one next to the S₄ stage (CONJECTURE: this is the OOM of C1/C7, whose kill I did not re-provoke). After the changes of §2–§6 nothing needs to be serialised (§6).

---

## 2. Legacy dense instances proved from the sparse certificates

### Design
`S3_check : S3cert.check = true` is a statement about *dense* `Matrix` data (`toMat 10 7 Data.S3.A` …). It used to be proved by four `decide +kernel` dense matrix products. Now:

* `SNFCert/Sparse/Bridge.lean` (new, hand-written, ≈ 60 lines)
  * `SparseMat.toDense m n X` (the dense `List (List ℤ)` view; this def was already in `SparseInstances.lean`, moved),
  * `toMat_toDense : toMat m n (SparseMat.toDense m n X) = SparseMat.toMat m n X` (for every `X`, no hypothesis),
  * `check_of_dense`: if `c.check = true` for a sparse certificate and the dense views of `c.A c.U c.V c.D c.Uinv c.Vinv` are the lists `A U V D Ui Vi`, then the dense `Certificate` built from `toMat` of those lists passes `Certificate.check` (a one-line corollary of `SparseCertificate.check_toCertificate`),
  * `Certificate.check_parts`: the four conjuncts of `check`.
* `SNFCert/SparseSmall.lean` (new): the S₃, S₄, C₂×S₃ sections of `SparseInstances.lean`, **moved verbatim** (same names, same namespace) so the legacy files can import them without waiting for S₅/S₆.
* `Instances.lean`, `InstancesC2S3.lean`: new theorem `X_dense_eq` (six list equalities, `decide +kernel`: "dense data = `toDense` of sparse data"), `X_check` from `check_of_dense`, and `X_UAV/X_UUinv/X_VVinv/X_diag` *derived* from `X_check` with `check_parts` (they are used by `NegativeTests.lean`, so the names and types had to stay).
* **Unchanged**: the statement text of `S3_group`, `S4_group`, `C2S3_group`, `S3_check`, `S4_check`, `C2S3_check`, `X_UAV` … (`git diff 95437fe -- SNFCert/Instances.lean`: only proofs, docstrings of the `*_check` theorems, and new helper theorems change), `Certificate.check`, `Certificate.sound`, `S3cert` etc.

### Trust
Nothing new is trusted: the sparse check and the list equality are kernel-evaluated; `check_of_dense` is proved. The gap "is this `A` the relation matrix of `BC_n(G)`" is exactly as before (it is what the BC model of C2/C7 attacks).

### Numbers — MEASURED (`python3 scripts/memprof.py 900 lake build <Module>`, dependencies warm)

| | before | after |
|---|---|---|
| `SNFCert.Instances` | 115.6 s, private 5.12 GB | **16.2–20.4 s**, private 1.36 GB |
| `SNFCert.InstancesC2S3` | 177.4 s, private 7.82 GB | **19.2–23.2 s**, private 1.69 GB |
| new `Sparse.Bridge` / `SparseSmall` | – | 9.2–17.2 s / 10.2–11.7 s (mostly the import floor) |
| `SNFCert.SparseInstances` | 46.6 s | 36.5 s |

(Two values per cell = two runs, before/after the container restart of this session; the second was on a slower machine state. Sequential saving over the four modules: ≈ 293 s → ≈ 55–70 s.)
The remaining ≈ 6–10 s above the import floor in `Instances*` are the `example … := by rfl` spot checks (elaborator `rfl` on `toMat` of the dense data), `checkSmith`, the `*_dense_eq` equalities and the data modules' own import.

Mutation tests (`SNFCert/NegativeTests.lean`) still build, and `lake build` is green; `#print axioms` listing: `docs/reports/R1_data/axioms_after_step2.txt` (identical after steps 3 and 6: `axioms_after_step3.txt`, `axioms_after_step6.txt`).

---

## 3. Elaboration cost of the generated dense data

`Data/Snf.lean` and `Data/C2S3.lean` are `List (List Int)` literals with many `-1`. C1 found that each `-1` costs ≈ 0.1 s of typeclass search.
`scripts/export_snf.py` now has `--ctor`: negative entries `-k` are written `Int.negSucc (k-1)`, non-negative ones stay numerals (same value: `-1` reduces to `Int.negSucc 0`; the `example … = -1 := by rfl` spot checks still pass by defeq). Default output of the script is byte-identical to the old files (checked with `cmp`), `--ctor` output is what is now committed (`-- GENERATED by scripts/export_snf.py --ctor …`).

**MEASURED** (`C2S3` data file, same file, `lake env lean --root=/ -o x.olean -i x.ilean -c x.c file.lean`, i.e. what `lake build` does; import-only floor 5.7 s):

| emission | `lean file` (no output files) | with `-o -i -c` (= what lake does) |
|---|---|---|
| `-1` numerals (old) | 42.4 s | **51.1 s** |
| every entry `Int.ofNat k` / `Int.negSucc k` | 10.5 s | 27.2 s |
| **negatives only as `Int.negSucc`** (adopted) | 12.7 s | **21.4 s** |

Findings: (i) the typeclass search was the main cost of elaboration (42 → 10 s), as C1 said; (ii) **the `.ilean` (language-server reference index) costs ≈ 15 s on a 200 KB literal file**, proportional to the number of constant references: the "all constructors" variant has 640 KB of `.ilean`, the adopted one 15 KB; (iii) linters are *not* the problem (`weak.linter.mathlibStandardSet` on: 11.7 s vs 12.5 s off); (iv) `noncomputable section` around the data does not help (33.9 s vs 32.5 s in `lake build`).
Result in the build (`lake build <Module>`): `Data.Snf` **36.7 → 18.5 s**, `Data.C2S3` **55.7 → 22.4 s** (22.2/25.8 s in an earlier run). Everything downstream still builds; axioms unchanged.

Not applied (measured, small gain): the same trick on the *sparse* data (`Int.ofNat k` → numerals): `Data/Sparse/S6` 36.5 → 30.9 s, `BCModelS4` 21.6 → 20.2 s; the stage generator `fInt` (`Int.ofNat` everywhere) was tested on the `Lits` module of the split stage: 61.6 s → 57.1 s (−7 %), also not applied (§4.3, §7).

---

## 4. The BC model stages

### 4.1 Where the time goes in `Stage/S4.lean` (single file, master)
`lean` with `set_option profiler true`, `set_option Elab.async false` (otherwise the profiler reports cumulative latencies of the asynchronous kernel checks, not per-theorem times), threshold 0, and `#eval IO.println "MARK:<phase>"` between the phases of the generated file (`scripts/memprof.py … lake env lean S4_prof3.lean`; the raw output is `docs/reports/R1_data/S4_stage_profile_by_phase.txt`).
Totals: wall 216 s, **CPU 215 s** (one thread — the kernel does not parallelise inside a `lean` process), private memory 1.8 GB; cumulative profile: *type checking 186 s*, elaboration 13.3 s, linting 4.1 s, typeclass inference 1.6 s, everything else < 1 s each.

**MEASURED, kernel time per phase** (sum of "type checking took" lines between the markers):

| phase (theorems) | S₄ (|G|=24, 107 symbols) | C₂×S₃ (|G|=12, 68 symbols) |
|---|---|---|
| `tab_eq`, `reps_eq` (table, cyclic reps) | 6.0 s | 0.7 s |
| subgroup rounds: `nw*_eq` (48 / 27 `newOf` theorems) | **67.3 s** (36 %) | 4.7 s |
| exponent, abelian list, characters, `ysOf`, `symbolsOfH` | 3.3 s | 1.7 s |
| 107 / 68 chunk theorems `c_j_eq` | **64.0 s** (35 %) | 12.3 s |
| `dropTrivialRows` in 12 groups `dd_g_eq` | **43.5 s** (23 %) | 3.5 s |
| gluing, `chunks_inRange`, lengths | 0.5 s | 0.2 s |
| **kernel total** | **184.6 s** | **23.2 s** |

Observations (all MEASURED unless marked):
* **O1. Kernel cost per step grows with the size of a theorem.** Round 3 of the subgroup enumeration as *one* theorem (`S2.map (GTab.newOf T reps) = nws3`): **104 s** (the file with both variants peaked at 5.0 GB private memory); the 30 per-subgroup theorems of the same round in the staged file: **43.6 s**. Likewise `dropTrivialRows` of S₄ in one piece: **77.6 s** vs **43.5 s** in 12 groups (the one-piece experiment files peaked at 5–6 GB private memory, the whole staged file at 1.8 GB). So C7's staging was worth ≈ 2× in time *beyond* just fitting in memory; finer pieces may pay again (not tried).
* **O2. Table lookup.** `GTab.mul i j = (tab.getD i []).getD j 0` walks two lists (≈ i + j steps). Re-implementing `closure`/`newOf` with the table as a Braun tree of Braun trees (`experiments/R1/MulBench.lean`) gives the same result (checked with the interpreter and by `decide +kernel` against the literal `nws3`) in **51.3 s instead of 104 s** (2.0×; |G| = 24 so log₂|G| ≈ 5 vs ≈ 24 steps). The ratio should grow with |G| (CONJECTURE).
* **O3. Dedup.** `dropTrivialRows` uses `acc.contains r` / `acc ++ [r]`. Replacing it by 256 hash buckets + reversed accumulator (`experiments/R1/DedupBench.lean`; interpreter check `fastRun chunksL == rowsL` is `true` for S₄) takes **25.1 s vs 77.6 s** for the whole S₄ fold (normalisation alone: 1.1 s). So only 3.1× on S₄, i.e. most of the 25 s is *not* the quadratic comparison but per-row overhead of hashing/`List.set`/instance unfolding. The benefit is asymptotic (§5). **No proof of `fastRun = dropTrivialRows` was written**; a sketch: invariant "x ∈ acc ⇔ x ∈ bucket (hash x % B)", one `List.getD_set` lemma, induction over the row list (≈ 60 lines; CONJECTURE that it goes through without surprises).
* **O4. `.ilean`.** Like §3, writing the `.ilean` of the generated stage file is a big part of its `lake build` cost: single-file S₄ stage = 216 s in `lean` vs 247 s in `lake build` (+ 31 s of olean/ilean/C output).
* **O5.** `Elab.async` does not help: the kernel checks of one file are effectively serial (async run 200 s, inline 216 s; CPU = wall).

### 4.2 The options listed in C7's "Not tried"
| option | status | measured / expected effect | risk |
|---|---|---|---|
| **split the stage into several files** | **implemented** (below) | S₄ stage 247 → 136 s wall on 4 cores | none for the proofs (generated, same statements); more files, +CPU |
| packed multiplication table (tree-shaped) | evaluated, **not implemented** | 2.0× on the largest block (O2); would cut `nw*` (36 %) and part of the chunks | changes `GTab.mul` (a `REVIEW:`-adjacent definition) or needs `W`-variants of `closure/conj/relC` + equality lemmas; medium |
| faster `dropTrivialRows` | evaluated, **not implemented** | 3.1× on S₄ (O3), asymptotic gain at larger groups | needs the ≈ 60-line equality proof; medium-low |
| different list representation | = the tree table above | – | – |
| precompute `T.one` / `T.inv` | not measured | `T.one` and `T.inv i` are *searches* (`find?` over all elements, each step a `mul`), re-run inside `conj`/`conjSub` for every element of every subgroup of every symbol: O(|G|²) mul-calls per `inv` (CONJECTURE: a large share of the chunk theorems) | needs equality for the concrete `T`, as above |
| finer staging (smaller theorems) | not tried | O1 suggests another ×1.2–2 | low (generator only) |
| `Int.ofNat` → numerals in generated literals | measured, **not applied** | S₆ data −15 %, `BCModelS4` −7 % | none; too small |

### 4.3 What was implemented: `StageGen.lean` `split` mode
`scripts/regen_stage.sh S4 2 split` (generator is UNTRUSTED as before; the kernel re-checks every theorem) writes
`SNFCert/BC/Stage/S4Parts/{Lits,A1,A2,A3,B,C}.lean` and the glue `SNFCert/BC/Stage/S4.lean` (same module name as before, so `BC2S4.lean`, `Axioms.lean`, the root need no change):

| part | content | needs |
|---|---|---|
| `Lits` | all 428 literal `def`s | `Stage` |
| `A1` / `A2` | table, `reps`, `newOf` theorems of rounds 1–2 / of round 3 | `Lits` (+ `s4E`) |
| `A3` | `step3`, `subgroups_eq`, `exp_eq`, `abs_eq`, characters, `ysOf`, `symbolsOf`, `symbols_eq`, `symbols_length` | `A1`, `A2` |
| `B` | the 107 `c_j_eq`, `chunks_eq`, `chunks_inRange` | `Lits` |
| `C` | the 12 `dd_g_eq`, `chunks_split`, `rows_dd` | `Lits` |
| glue `S4` | `rows_eq`, `rows_length` | `A3`, `B`, `C` |

**Checks (all done):** the multiset of `theorem …` lines of the 7 files equals that of the old single file (246 = 246, `diff` of the sorted lines is empty); the sorted `def` lines have the same md5; `lake build` green; `#print axioms` listing identical (`axioms_after_step6.txt` = `axioms_after_step3.txt`); `bash scripts/run_symbol_tests.sh` → 5 × OK; `bash scripts/check_cokernels.sh` → 8 × OK (S₄ `(ℤ/2)³`, C₂×S₃ `(ℤ/2)⁵×ℤ/4`, …). The model functions were not touched, but both scripts were re-run as asked.

**MEASURED:** `python3 scripts/memprof.py 1500 lake build SNFCert.BC.Stage.S4` → **136.4 s wall, 283 s CPU, 3.76 GB private** (single file: 247.4 s, 247 s CPU).
Caveats: (a) the critical path is now `Lits` → `B` (≈ 20 + 64 s of kernel + import floors); (b) CPU goes *up* by ≈ 36 s (six extra Mathlib imports); (c) `Lits` alone is expensive: **MEASURED** standalone (`lean --root=/ … Lits.lean`, same options as lake): 25.0 s with no output files, 25.8 s with `-o`, 26.3 s with `-o -c`, **61.8 s with `-o -i`** — i.e. ≈ 36 s of its 62 s is writing the `.ilean`, and the cost is linear in the number of literal entries (the first half of the file: 14.9 s → 35.3 s). Writing `Int.ofNat k` as numerals changes it only to 57.1 s (`.ilean` 759 KB → 480 KB). In the post-restart sequential run `Lits` took 85 s on a machine that was ≈ 1.2× slower.

---

## 5. Scaling: what limits `BC_2(S₅)` / `BC_2(A₅)` from the definition? (CONJECTURE, with COMPUTED inputs)

`python3 scripts/count_symbols.py GROUP n` (`scripts/count_symbols.py`, UNTRUSTED Python re-implementation of the recipe in `SNFCert/BC/Model.lean`; validated: S₃ n=2/3 → 11/18, C₃ → 5, C₂×S₃ → 68, S₄ → 107 symbols = the oracle counts, S₄ → 542 rows = Lean). Output: `docs/reports/R1_data/symbol_counts.txt`.

| | S₃ | C₂×S₃ | S₄ | **A₅** | **S₅** |
|---|---|---|---|---|---|
| \|G\| | 6 | 12 | 24 | 60 | 120 |
| subgroups / abelian ≠ 1 | 6 / 4 | 16 / 12 | 30 / 20 | 59 / 36 | 156 / 86 |
| symbols (columns), n=2 | 11 | 68 | 107 | **209** | **749** |
| rows after `dropTrivialRows` (upper bound, = exact for S₄) | 26 | 163 | 542 | **2 939** | **15 040** |
| non-trivial raw (C) rows fed to dedup | 36 | 432 | 1 992 | 11 580 | 84 840 |
| `closure` calls in the 3 `joinStep` rounds | 36 | 195 | 661 | **2 633** | **13 948** |
| `acc.contains` comparisons (model, estimate) | 298 | 21 294 | 459 970 | 16.1 M | 619 M |

(A₅ with n = 3: 434 symbols, ≈ 6 700 rows.)

**Cost model (fitted, two data points ⇒ weak):** per-phase kernel time of §4.1 divided by the matching operation count gives
* subgroup rounds: 0.102 s per `closure` call at |G|=24, 0.024 s at |G|=12 ⇒ per call ∝ |G|^2.1;
* chunks: 0.60 s per symbol at |G|=24, 0.18 s at |G|=12 ⇒ per symbol ∝ |G|^1.7;
* dedup: 93 µs per comparison (S₄; 164 µs for C₂×S₃, which has a larger fixed share);
* table: ∝ |G|^3.2 (5.5 s vs 0.6 s).

| kernel time, current functions | S₄ (measured) | **A₅ (extrapolated)** | **S₅ (extrapolated)** |
|---|---|---|---|
| subgroup rounds | 67 s | ≈ 1 800 s | ≈ 40 000 s |
| chunk theorems | 64 s | ≈ 600 s | ≈ 7 000 s |
| dedup | 43 s | ≈ 1 500–2 600 s | ≈ 58 000–100 000 s |
| table / misc | ≈ 10 s | ≈ 130 s | ≈ 1 000 s |
| **total** | **185 s** | **≈ 1–1.5 h** | **≈ 30 h** |

So **with today's functions `BC_2(A₅)` is within reach of a patient (and parallelised) kernel run, `BC_2(S₅)` is not**; the first stage that blows up is `dropTrivialRows` (quadratic in the number of rows: 15 040 rows ⇒ 619 M comparisons), then the `closure` calls (O(|G|²) each, because `mul` is a list walk and `one`/`inv` are searches). Memory is not the limit once the stage is split (private memory was 1.8 GB for S₄; the largest single objects are the accumulator literals, ≤ rows × 12 groups).
What would be needed — algorithmic, not hardware (in the order I would try them):
1. hash/sort based dedup with a proof of equality to `dropTrivialRows` (O3; removes the quadratic term; estimated A₅ dedup ≈ 25 min → a few min, CONJECTURE);
2. tree-shaped multiplication table and precomputed `one`/`inv` (O2; ≥ 2× now, more with |G|; `closure` per call becomes O(|G|·log|G|·…));
3. finer theorems (O1) and more parallel parts (the pieces `B`/`nw*` are embarrassingly parallel: one theorem per symbol / per subgroup);
4. a different *definition-level* choice, which is the student's call and is NOT something I did: (C) is imposed for all `g ∈ G` (C2 decision D2); for generators of `G` only it would cut the raw rows by ≈ |G|/#gens (CONJECTURE that the row lattice is the same; it would need a proof or a new decision on the definition).
Beyond the model: the sparse SNF certificate for the 2 939 × 209 (A₅) matrix is a different, much smaller problem (C1: S₆ = 591 × 259 checks in 11.6 s); Julia/OSCAR would have to produce it (not available in the cloud).

---

## 6. Build ergonomics: does a default `lake build` fit in 8 GB?

**Yes, after the changes (MEASURED).** I created a memory cgroup (`/sys/fs/cgroup/memory/r1_8g`, `memory.limit_in_bytes = 8 GiB`), removed `.lake/build` (Mathlib cache kept) and ran the *default parallel* build inside it:

```
python3 scripts/memprof.py 2400 lake build      # started via `echo $$ > …/cgroup.procs; exec …`
```
| configuration | wall | CPU | peak private (sum over procs) | cgroup high-water (incl. page cache) | limit hit (`failcnt`) |
|---|---|---|---|---|---|
| after §2 + §3 (S₄ stage still one file) | 357.6 s | 766 s | 4.41 GB | 7.21 GB | 0 |
| **after §2 + §3 + §4.3 (final)** | **235.4 s** | 721 s | **3.95 GB** | 5.84 GB | 0 |

(The "peakRSS 29 GB" printed by the sampler is a sum over the parallel `lean` processes that double-counts the shared Mathlib mapping; ignore it. Baseline parallel clean build: not re-run by me; C7 reports it OOM-killed at 15 GB — READ.)
Caveat: this is a cgroup limit on a 15 GB box, not an 8 GB machine; page cache is reclaimable, so a real 8 GB host should behave like this but I did not test one.

Therefore no `lakefile` change was needed to "mark" heavy modules; I did not touch `lakefile.toml`. The only knob left for time (not memory) is the critical path: `Lits` → `B` of the S₄ stage (§4.3) and the import floor of ≈ 10 s per module.

---

## 7. What I did not do / could not verify
* **No baseline parallel `lake build`** (it OOM-kills per C7; I did not want to provoke it); baseline numbers are sequential sums. The only parallel numbers are *after* my changes.
* **Post-restart noise.** The container restarted twice during the last hour. The sequential "after" profile (`build_profile_after*.tsv`) therefore mixes a faster pre-restart state (first 20 modules) with a slower, cold-page-cache state (`BC.Group` = 638 s and `NegativeTests` = 552.8 s are cold-page-cache artifacts of a restart — `NegativeTests` re-measured warm: 9.1 s and 9.5 s, `lake env lean SNFCert/NegativeTests.lean`; the other modules after the restart are ≈ 1.2× slower than the same modules before). I use it only for individual modules in §2–§3 where both runs are quoted; the totals of §6 come from single uninterrupted runs. A clean sequential "after" total was not obtained.
* **Open item: `Lits` is the serial prefix of the S₄ critical path** (≈ 62 s standalone, 36 s of it `.ilean`; §4.3). My first guess — that the `Int.ofNat` emission was to blame, as for the dense data — was **tested and is mostly wrong** (−7 %), so `fInt` was left alone. A possible, **untested** remedy: split `Lits` along its three independent segments (subgroup/character/symbol literals ≈ 1 000 lines | chunk literals `c_j` ≈ 2 800 lines | accumulators `grp_g`/`acc_g` ≈ 3 700 lines) and put the last into part `C`; my estimate of the critical path is then ≈ 110 s instead of 136 s (CONJECTURE; ≈ −20 %).
* **Tree table, hash dedup, precomputed `inv`**: evaluated or reasoned, not integrated. `experiments/R1/*.lean` are scratch benchmarks (not imported by the root; they contain `#eval` and no proofs).
* **Scaling table** is a power-law fit through two data points (C₂×S₃, S₄) plus operation counts from my Python re-implementation (whose dedup comparison count uses its own symbol order and ignores (V)/(B2) rows): good for orders of magnitude, not for a schedule. The actual A₅ run (`GroupEnum` for `alternatingGroup (Fin 5)`, kernel reduction of the Mathlib `Perm` table, …) was **not attempted**.
* The sparse data / stage literals still use `Int.ofNat` (measured small gain, §3).
* I did not diff `#print axioms` against a *pre-change* run (I only have post-change listings, all consistent with C1/C7's reports); the kernel-checked statements `S3_group` etc. were not changed (§2).
* Timings come from one container with noisy neighbours; differences below ≈ 1–2 s are noise.

## 8. Ranked list of optimisations
| rank | change | status | measured gain | risk |
|---|---|---|---|---|
| 1 | dense instances via sparse bridge | **done** | −290 s sequential, −3.8/−6.1 GB private | low (statements unchanged, proved) |
| 2 | split the S₄ stage (parallel files) | **done** | wall 247 → 136 s on 4 cores; full clean build 357 → 235 s | low (generated; same statements); +CPU |
| 3 | ctor emission for dense data | **done** | −44 s sequential (`.ilean` finding) | none |
| 4 | hash/sort dedup + equality proof | open | 3.1× on S₄ now; removes the quadratic term for A₅+ | medium (proof) |
| 5 | tree table + precomputed `one`/`inv` | open | 2.0× on the biggest block; more at larger \|G\| | medium (touches `GTab` or needs `W` variants) |
| 6 | split `Lits` into 3 literal modules | open (untested) | critical path ≈ 136 → 110 s (CONJECTURE); numeral emission alone: −7 % (measured) | low |
| 7 | finer theorems | open | O1: ×1.2–2 (CONJECTURE) | low |
| 8 | numerals in sparse data / stage literals | skipped | 5–15 % of those modules | none |

## 9. Commands (reproduction)
```
export PATH="$HOME/.elan/bin:$PATH"; bash scripts/cloud_bootstrap.sh
python3 scripts/profile_build.py docs/reports/R1_data/build_profile_clean.tsv --clean     # step 1 (one module at a time)
python3 scripts/memprof.py 900 lake build SNFCert.Instances                                   # time, CPU, private/file RSS
python3 scripts/export_snf.py --ctor certs/snf_certificates.txt SNFCert/Data/Snf.lean          # step 3
python3 scripts/export_snf.py --ctor certs/c2s3_certificate.txt SNFCert/Data/C2S3.lean
bash scripts/regen_stage.sh S4 2 split                                                        # step 4/6 (regenerates S4Parts/* + S4.lean)
python3 scripts/count_symbols.py A5 2                                                         # step 5
bash scripts/run_symbol_tests.sh; bash scripts/check_cokernels.sh                             # differential tests
lake env lean experiments/R1/DedupBench.lean; lake env lean experiments/R1/MulBench.lean      # O2, O3
```
