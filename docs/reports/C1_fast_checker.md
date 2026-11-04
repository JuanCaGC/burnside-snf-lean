# C1 — sparse, fast certificate checker: report

Branch `claude/focused-edison-0hrzfk`. All acceptance criteria hold (see §6). Wall-clock for the whole task ≈ 1 h 20 min.

## 1. What was built
| file | content |
|---|---|
| `scripts/export_snf_sparse.py` | `certs/*.txt` (and, for S₃/S₄, the old dense `SNFCert/Data/Snf.lean`) → `SNFCert/Data/Sparse/<Name>.lean`: sparse row lists `A U V Uinv Vinv T=U·A`, diagonal list `d`. Reuses `export_snf.parse`. Python asserts (`T·V = D`, `U·Uinv = 1`, `V·Vinv = 1`) are sanity only. |
| `SNFCert/Data/Sparse/{S3,S4,C2xS3,A5,D5,D7,S5,S6}.lean` | GENERATED (largest: S₆, 210 KB; dense S₆ would be ≈ 350 k numbers). |
| `SNFCert/Sparse/Defs.lean` | `SRow`, `SparseMat`, `SparseMat.toMat`, `SparseMat.WF` (Bool), `addRow`/`mulS`/`idS`/`diagS`, Braun tree `RowTree`. |
| `SNFCert/Sparse/Soundness.lean` | `toMat_mulS`, `SparseCertificate`, `.check`, `.sound`, `.sound_of_invariants`. |
| `SNFCert/SparseInstances.lean` | the 8 certificates, invariants, groups, negative tests, sparse = old dense data for S₃/S₄/C₂×S₃. |
| `scripts/bench_sparse.py` | per-certificate timing (imports + the five conjuncts), baseline-subtracted. |
| `SNFCert/Axioms.lean`, `SNFCert.lean` | additions only. No existing statement or file was touched. |

## 2. Results (this cloud container; 4 cores; noticeably slower than the student's Mac)
"net" = wall-clock of a file with the certificate's five conjunct theorems minus the same file without them
(≈ 6.5 s of Mathlib/`SNFCert.Sparse.Soundness` import). `python3 scripts/bench_sparse.py <scratch> S3 S4 …`.

| certificate (m×n) | group (verified) | old dense kernel, whole file* | new sparse, net |
|---|---|---|---|
| S₃ (10×7) | ℤ/2 | (with S₄) 121 s | < 1 s |
| S₄ (54×32) | (ℤ/2)³ | 121 s (S₃+S₄ file) | 0.4 s |
| C₂×S₃ (59×42) | (ℤ/2)⁵×ℤ/4 | 179 s | 0.8 s |
| A₅ (45×26) | (ℤ/2)³ | not available | 0.3 s |
| D₅ (26×16) | (ℤ/2)² | not available | 0.5 s (noise) |
| D₇ (50×29) | (ℤ/2)²×ℤ/4 | not available | 0.7 s |
| S₅ (142×68) | (ℤ/2)⁶×ℤ/4 | not feasible (dense) | 1.6 s |
| S₆ (591×259) | (ℤ/2)³¹×(ℤ/4)³×ℤ/8 | not feasible (dense) | 11.6 s |

\* `lake env lean SNFCert/Instances.lean` and `SNFCert/InstancesC2S3.lean` (includes the ≈ 6–10 s import, so the dense
numbers are slightly pessimistic; CLAUDE.md quotes 34 s / 57 s on the Mac, i.e. this container is ≈ 3× slower for
kernel work). The ratio (≥ 100× for C₂×S₃) is what matters. `SparseInstances.lean` as a whole (all 8
certificates, 6 negative tests, 3 dense-agreement checks) takes 39 s; a full `lake build` takes ≈ 4 min.

Per-conjunct for S₆ (net of the 6.9 s baseline, final code, one run each): shape ≈ 0.2 s, `U·A=T` ≈ 2.7 s, `T·V=D` ≈ 0.1 s, `U·Uinv=1` ≈ 4.6 s, `V·Vinv=1` ≈ 0 s.

## 3. Design
* **Representation.** Row = `List (ℕ × ℤ)` (column, value); matrix = list of rows. `toMat m n X i j` is *defined* as the sum of the
  values stored at column `j` of row `i`; that is exactly its spec lemma (`SparseMat.toMat_apply`, by `rfl`). For `WF` data it is
  the unique stored value or `0` (`toMat_apply_of_mem`, `toMat_apply_of_not_mem`).
* **Product.** `vecMulS`: combination of rows of `Y` scaled by the entries of the row of `X`; `addRow` is a sorted merge, structural
  on a fuel (`r.length + s.length`, never runs out; if it did the result is `r ++ s`, still correct).
  `toMat_mulS : toMat m n (mulS X Y) = toMat m k X * toMat k n Y` under "all columns of `X` are `< k`" — **no sortedness or nonzero hypothesis is
  needed for soundness** (`SRow.val_addRowF` holds for every fuel and order). Sorted + nonzero matter only for *completeness* (the
  merged output is normalised, so structural list equality with the supplied `T` succeeds).
* **Certificate.** `SparseCertificate m n` = `A U V Uinv Vinv T d`. `check = checkShape && checkUA && checkTV && checkUUinv && checkVVinv`;
  `T = U·A`, `T·V = diagS m d`, `U·Uinv = idS m`, `V·Vinv = idS n` are structural list equalities (idea 2, 4, 5 of the brief). `D` is
  diagonal by construction (`diagS`); `IsDiagRect` is proved in general (`isDiagRect_toMat_diagS`).
* **Soundness** reduces to the existing development: `check_toCertificate : c.check = true → c.toCertificate.check = true`, then
  `Certificate.sound` (unchanged). `SparseCertificate.sound` has the same conclusion as `Certificate.sound` for
  `toMat m n c.A` and `toMat m n c.D`. Instances prove each conjunct separately by `decide +kernel` and assemble with `check_of_parts`.
* Everything is structural recursion on `List`/`ℕ`/`RowTree`; no `partial`, no WF recursion, no `Array`.

## 4. What I tried — and what mattered
Profile first: the cost of a kernel step is large (10–60 µs), so the number of steps is what counts.
1. **`-1` literals in the generated data** (found by `set_option profiler true`): `(0, -1)` costs ≈ 0.1 s of *typeclass inference* each
   under `import Mathlib` (one U matrix of S₅: 17.7 s of 25 s; S₆ data > 10 min, killed). Emitting `Int.ofNat k`/`Int.negSucc k`
   brings S₆'s data file to 16 s total (≈ 10 s elaboration). **This also applies to the old dense data files** (idea 3 of the brief: it was the right one, but the cost is in
   elaboration, not in the kernel).
2. **Sparsity + supplied `T`**: S₄ went from 121 s (whole dense file S₃+S₄, here) to ≈ 1 s. First version of the sparse code (`Y.getD l []`): S₄ 0.7 s, C₂×S₃ 1.7 s, but S₆ 48 s.
3. **Random access dominated S₆**: 591 `getD` lookups in a 591-row list ≈ 10 s (`List.getD`, a structural `getRow`, `List.drop … |>.headD`: all
   within 20 %). A direct `List.rec`-based lookup was ≈ 3× faster but needs `noncomputable` — **not adopted**. Adopted: **Braun tree** of the rows of `Y`
   (`RowTree.ofList`, `get`; `get_ofList : (ofList Y).get l = Y.getD l []`, ≈ 45 lines of proof). S₆: 48 s → 20 s.
4. **`diagS` with `d.getD i 0`** was also random access (≈ 12 s of `T·V = D` for S₆); replaced by `diagFrom`, which consumes `d` as it goes: 20 s → 11.6 s.
5. **Did not help / not tried:** per-conjunct split vs. one `decide` on `check` (not re-measured for the sparse code; I kept the split as CLAUDE.md recommends); Nat/sign-split encoding (idea 6: not tried — profile never pointed at `Int` arithmetic).
6. Remaining S₆ cost is mostly `U·A` / `U·Uinv` (≈ 2800 row merges each) plus tree building; further gains are possible but not needed.

## 5. What is trusted (precisely)
1. **Exporter output** (`SNFCert/Data/Sparse/*.lean`) — only as *untrusted data*: Lean re-checks every equality; a wrong file makes `check` false, not a wrong theorem.
2. **`SparseMat.toMat`** (glue; REVIEW: entry `(i,j)` = sum of values stored at column `j` of row `i`, `getD i []` for missing rows; entries with column `≥ n` are ignored).
3. **`diagS`/`idS`** meaning: `diagS m d` has row `i = [(i, dᵢ)]` (empty if `dᵢ = 0`); `D := toMat m n (diagS m d)`; the final group statement is about `diagEntry D`. Used in the statement
   of `SparseCertificate.sound`, not in `Certificate.sound`.
4. **`SparseMat.WF`** is *not* trusted for soundness beyond what the proof uses (columns `< n` of `U`, `T`, `V` via `WF_col_lt`); sortedness, nonzero values, `d.length = min m n` and the row counts are extra
   checks that are never used in the proof (they make the stored value the entry and make the lists comparable).
5. The statement `S*_sparse_group` is about `Coker (toMat m n Data.Sparse.X.A)`. The link "this `A` is the relation matrix of `BC₂(G)`" is **still not proved** (Task C2).
   For S₃, S₄, C₂×S₃ `X_sparse_eq_dense` proves that the sparse `A U V Uinv Vinv D` are exactly the old dense lists. For A₅, D₅, D₇, S₅, S₆ there are no dense Lean lists.
6. Standard: Lean kernel, `Classical.choice`, `propext`, `Quot.sound`. `#print axioms`: all new theorems list only these (the two `*_corrupt_check` theorems only `propext`). No `sorry`, `native_decide`, new `axiom`.

## 6. Acceptance criteria
* `lake build` passes (≈ 4 min). One earlier full build was killed (exit 137, out of memory, on the *old* `SNFCert.InstancesC2S3`) while a leaked experiment of mine was eating 2.8 GB; the rerun passed. I did not measure the memory of the dense files; I only know the container has 16 GB and the build was killed while running several jobs in parallel.
* Kernel time ≤ 5 s for S₄, C₂×S₃: 0.4 s, 0.8 s. ≤ 60 s for S₆: 11.6 s. ✔
* Negative tests (`decide +kernel`): `S4cert_corrupt_check` (one entry of `A`), `…corruptD` (diagonal), `…corruptUinv`, `…corruptT`, `…corruptWF` (explicit stored zero in `V`), `S6cert_corrupt_check` all `= false`. ✔
* Existing statements and files untouched; only `SNFCert.lean` (import line) and `Axioms.lean` (additions). ✔

## 7. Caveats
* Timings come from one container with noisy neighbours; differences below ≈ 0.5 s are noise (e.g. D₅ and S₃ "net" values).
* The old dense times are for whole files (include import); I did not time the old checker on A₅…S₆ (would not finish / run out of memory).
* S₃/S₄ sparse data were converted from the dense `Data/Snf.lean` because `snf_certificates.txt` is not in the repository.
* New style-linter warnings (long lines, `show` vs `change`) in the new files were left; no functional warnings.
