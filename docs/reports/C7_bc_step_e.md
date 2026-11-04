# Report C7 — `BC₂(C₂×S₃)` and `BC₂(S₄)` proved in Lean from the definition

Branch `claude/youthful-cerf-w46wwh` (written by Claude, AI-assisted; everything is to be reviewed by the student).
Starting point: master after C1 (sparse checker) and C2 (`BCModel`, `BC2_S3`). Brief: `tasks/C7_bc_step_e.md`.

## Result
| theorem (file) | statement | axioms |
|---|---|---|
| `SNFCert.BC.BC2_C2S3` (`SNFCert/BC/BC2C2S3.lean`) | `Nonempty (BCModel 2 c2s3E ≃+ ((Fin 5 → ZMod 2) × ZMod 4))` | `propext, Classical.choice, Quot.sound` |
| `SNFCert.BC.BC2_S4` (`SNFCert/BC/BC2S4.lean`) | `Nonempty (BCModel 2 s4E ≃+ (Fin 3 → ZMod 2))` | `propext, Classical.choice, Quot.sound` |

No `sorry`, no `native_decide`, no new `axiom`. Both are added to `SNFCert/Axioms.lean` and to the root imports.
`BCModel` is exactly the C2 definition (`PresentedGroup (relationRows).length (symbols).length relationRows`); **no `REVIEW:`
definition of C2 was modified** (see "What changed in existing files").

## Pipeline (what is proved, in order)
```
Mathlib group + GroupEnum (C2)
  └─ tab_eq        s4E.tab = T                      T := ⟨24, literal table⟩                (decide +kernel)
  └─ subgroups_eq  T.subgroups = subsL              3 joinStep rounds, one theorem per known subgroup and round
  └─ exp_eq, abs_eq  exponent = 12, abelian H ≠ 1 (23 of them for S₄)
  └─ per abelian H:  chars_eq (T.chars D H), ys_eq (T.ysOf H), symsOf_eq (symbols of H)
  └─ symbols_eq    T.symbols 2 = symsAll            107 symbols, one `def symJ` each
  └─ c_J_eq        chunk T D symsAll symJ = cJ      one theorem per symbol: its (C), (V), (B2) rows, RAW
  └─ dd_g_eq       dedupRun acc_{g-1} grp_g = acc_g  `dropTrivialRows` folded in 12 groups of chunks
  └─ rows_eq       T.relationRows 2 = rowsL         542 rows
  └─ chunks_inRange  every column of every RAW row is < #symbols
BC2S4.lean:  rowsAgree rowsL Data.A = true ⇒ relMatrix = toMat A  ⇒ SparseCertificate.check (U·A=T, T·V=D, U·Uinv=1, V·Vinv=1)
             ⇒ Coker ≃ ℤ/2 × ℤ/2 × ℤ/2 ⇒ nonempty_equiv_congr (rows.length = 542, #symbols = 107) ⇒ BC2_S4
```
Files: `SNFCert/BC/Stage.lean` (generic gluing lemmas, hand-written), `SNFCert/BC/StageGen.lean` (UNTRUSTED generator,
`scripts/regen_stage.sh GROUP`), `SNFCert/BC/Stage/{C2xS3,S4}.lean` (GENERATED: literals + `computation = literal` theorems),
`SNFCert/BC/RowAgree.lean`, `SNFCert/BC/BC2{C2S3,S4}.lean`, `SNFCert/Data/Sparse/BCModel{C2xS3,S4}.lean` (GENERATED certificate data via
`scripts/regen_bc_sparse.sh`), `certs/bc_model_{c2xs3,s4}_n2.txt`, `scripts/memtime.py` (this machine has no `/usr/bin/time`).

## Why each `computation = literal` theorem is faithful
All literals are *untrusted text* produced by running the very same Lean functions in the interpreter (`StageGen.lean`);
what is trusted is the kernel-checked statement. The statements are about the original model functions:
* **`rfl` re-expressions** (`Stage.lean`, no content): `ysOf_eq`, `symbolsOfH_eq`, `symbols_eq`, `relationRows_eq`, `joinStep_eq`,
  `dropTrivialRows_eq` say `model function = same function with an intermediate result as an explicit argument`
  (`ysOfW`, `symbolsOfHW`, `chunk`, `newOf`/`joinFinish`, `dedupRun`). Every one is proved by `rfl`.
* **gluing lemmas** (proved, short): `subgroups_stage` (fixpoint iteration after 2 changing rounds and one round that keeps the
  length), `flatMap_stage` (`l.flatMap f = cs.flatten` from `Forall₂ (f a = c)`), `joinStep_stage`, `joinStep_length_stage`,
  `symbols_stage`, `ysOf_stage`, `symbolsOfH_stage`, `relationRows_stage`, `dedupRun_append`.
* **kernel theorems**, all with *closed* arguments (constants), so no stage recomputes an earlier one:
  `tab_eq` (`E.tab` is the C2 definition `GroupEnum.tab`, evaluated on the Mathlib `Perm (Fin 4)`), `reps_eq`
  (`T.cyclicReps`), `nw{r}_{i}_eq` (`newOf T reps G = literal` for each known subgroup), `step1/2/3`, `exp_eq`, `abs_eq`,
  `cs{i}_eq` (`T.chars D H`), `ys{i}_eq` (via `ysOf_stage`), `symsOf{i}_eq`, `c{j}_eq`, `dd{g}_eq`, `chunks_inRange`.
  Then `subgroups_eq`, `symbols_eq`, `rows_eq` follow by the gluing lemmas, so e.g. `rows_eq : T.relationRows 2 = rowsL`
  is a statement about the unchanged `GTab.relationRows`.
* A wrong literal can only make a `decide +kernel` fail; it cannot make a false theorem. The final statements of `BC2_*`
  mention only `BCModel 2 E` and the target group.
* New instance: `deriving instance DecidableEq for Sym` (in `Stage.lean`; only needed to *state* equalities of symbol lists;
  the model keeps using its derived `BEq`).

## Closing C2's deviation 6 for these two groups
C2 noted that a failed `colOf` lookup would silently drop a term. `chunks_inRange` (kernel) says that every column of every *raw*
row (before normalisation, so a failing pair of lookups cannot cancel) is `< #symbols` for C₂×S₃ (68) and S₄ (107).

## Measurements (this container: 4 cores, 15 GB; peak RSS of the process tree; the Mathlib import alone is ≈ 6.4–7 GB peak RSS)
| step | time | peak RSS |
|---|---|---|
| baseline, before any change: kernel `s4E.tab.subgroups.length = 30` | 158 s | 12.4 GB |
| baseline `c2s3E.tab.subgroups.length` | 22 s | 7.8 GB |
| `Stage/C2xS3.lean` (final) | ≈ 46 s (import ≈ 9 s) | 6.9 GB |
| `Stage/S4.lean`, first version (one theorem per `joinStep` round, `dropTrivialRows` in one piece) | 519 s | 12.4 GB |
| `Stage/S4.lean`, `joinStep` per subgroup | 360 s | 11.6 GB |
| `Stage/S4.lean`, final (+ `dropTrivialRows` in 12 groups) | **350 s** | **8.2 GB** |
| `dropTrivialRows` of S₄'s 2568 raw rows in one kernel evaluation (isolated) | 100 s | 11.8 GB ← the memory hog |
| `BC2C2S3.lean` | 12 s | 6.5 GB |
| `BC2S4.lean`, final (`rowsAgree`) | **19 s** | 6.7 GB |
| `BC2S4.lean` with the dense `denseRows` comparison (first version) | 115 s | 10.5 GB (dense comparison alone: 75 s) |
| `scripts/regen_stage.sh S4` (interpreter) / `regen_bc_sparse.sh S4` (Dump + `snf_py.py` + export) | 42 s / 42 s | 6.4 GB |

Where the time goes (profile of the previous version of the S₄ module, 316 s, threshold 1.5 s; the final version was only timed as a whole): the ≈ 48
`newOf` theorems of the three subgroup rounds ≈ 2 s each, the old one-piece `dropTrivialRows` 87 s (now split into 12 `dd` groups),
and ≈ 130 s for the 107 `c{j}_eq` (≈ 1.2 s each, below the profiler threshold — this last figure is inferred from the total, not measured per theorem).
Not optimised further (every `T.mul` walks list rows; a packed table would be the next lever, but it changes `GTab`).

`lake build` on a clean `.lake/build` (Mathlib cache present): **the default parallel build is OOM-killed (exit 137) on the old dense
files `SNFCert.Instances` / `SNFCert.InstancesC2S3`** when they run next to the S₄ stage module (the failure C1/C2 already saw; those two files
need 11.1 GB / 11.9 GB peak and 158 s / 251 s *alone* here, far more than my modules). Building the heavy modules one at a time works:
`lake build SNFCert.Instances; lake build SNFCert.InstancesC2S3; lake build SNFCert.BC.Stage.S4; lake build` — all green
(158 s + 251 s + 350 s + the remaining ≈ 2 min; the final `lake build` of everything else took 34 s once those existed). `lake` has no `-j` option in this version.

## Differential tests after the work (no model definition changed, re-run anyway)
`bash scripts/run_symbol_tests.sh`: S₃ n=2 (11), S₃ n=3 (18), C₃ n=2 (5), S₄ n=2 (107), C₂×S₃ n=2 (68): all **OK**, equal to `certs/oracle/*`.
`scripts/check_cokernels.sh`: all 8 rows **OK** (S₄ `(ℤ/2)³`, C₂×S₃ `(ℤ/2)⁵×ℤ/4`, …).

## What changed in existing files
* `SNFCert.lean`, `SNFCert/Axioms.lean`: import lines / `#print axioms` additions only.
* Nothing in `SNFCert/BC/{Group,Char,Model}.lean`, `Presentation.lean`, `Sparse/`, `Checker.lean` was edited. No statement of an existing theorem changed.
* `scripts/__pycache__/*.pyc` (already tracked in master) are left alone.

## What is still NOT proved (honest list)
1. **Independence of the `GroupEnum` order** (as in C2): the presentation depends on the order of `els` only up to relabelling generators; not proved.
   `s4els` / `c2s3els` are complete and duplicate-free (kernel), `tab_spec` is proved.
2. **Completeness of the subgroup enumeration** (`GTab.subgroups` = closure of cyclic subgroups under joins, fixpoint after three rounds):
   Lean now certifies that the staged run reaches a fixpoint (`step3`), and counts/symbol sets agree with GAP's via the oracle, but "every subgroup is found" is not a theorem.
3. **Completeness of `T.chars`** (all homomorphisms `H → ℤ/D`): `charsCountOK` in `Tests.lean` (`|H^∨| = |H|`) was *not* re-run in the kernel for these two groups; the agreement with the oracle's symbol sets is the evidence.
4. The (B2) side condition (`some b_k ∈ ⟨δ⟩` ⇔ "`β|_{ker δ}` has a zero entry") was checked in the kernel only for S₃ (C2); not for C₂×S₃, S₄.
5. `relationRows` normalises/cleans (merged columns, zero coefficients, zero rows, repeated rows dropped); that this does not change the row lattice is still part of the definition, not a theorem. Also (C) is imposed for all `g ∈ G` (C2's decision D2), not just generators.
6. The link **definition in Lean = definition in the paper** (the spec `docs/spec/bc_definition.md` and the `REVIEW:` definitions) is the student's review; agreement with the independent Julia implementation shows two implementations of the spec agree, not that the spec is the paper.
7. `StageGen.lean`, `snf_py.py`, the exporters are untrusted by design (kernel re-checks); `RowAgree.lean` *is* part of the trusted chain but is proved (`relMatrix_eq_of_rowsAgree`).
8. Timings are from one container with noisy neighbours; memory numbers include the ≈ 6.4–7 GB Mathlib baseline (mostly memory-mapped), so "8.2 GB" means ≈ 2 GB of additional working memory.

## Log
- Step 0 `bash scripts/cloud_bootstrap.sh`: OK.
- `2a136f7` staging lemmas + generator + `Stage/C2xS3.lean` (49 s). `dfa1ac1` `BC2_C2S3`. `67ed07c` `BC2_S4` (first version: stage 519 s/12.4 GB, `BC2S4` 115 s).
  `5fa5bc0` `rowsAgree` instead of the dense comparison. `4ebe10e` per-subgroup `joinStep` and grouped `dropTrivialRows` (S₄ stage 350 s/8.2 GB), `chunks_inRange`.
- Dead ends: none that failed; the first S₄ stage module was correct but too memory-hungry (12.4 GB), which is what the later commits fixed.
- Not tried: packing the multiplication table (would speed everything but touches `GTab`); splitting the S₄ stage into several files for parallel `lake` jobs.
