# Task C1 — sparse, fast certificate checker (Lean + Python)

Read first: `CLAUDE.md`, `SNFCert/Checker.lean`, `SNFCert/Instances.lean`, `docs/related_work.md` §1.

## Goal
Make the kernel check of SNF certificates **orders of magnitude faster** and able to handle the bigger
certificates in `certs/` (S₅ 142×68, S₆ 591×259), without weakening what is proved. The final soundness
statement must be the same as for `Certificate.sound`: from `check = true` get
`Nonempty (Coker A ≃+ (Fin (freeRank (diagEntry D)) → ℤ) × Π i, ZMod ((torsionInvariants (diagEntry D)).get i))`.

## Why this should work
Current checker: dense Mathlib `Matrix`, `decide +kernel`: S₄ ≈ 34 s, C₂×S₃ ≈ 57 s. The data are *very* sparse
(nonzero fraction: A 0.8–7 %, U 0.8–15 %, V 1–10 %; S₆: A 1247 / 153 069 entries, U 2792 / 349 281). A dense
product of the S₆ matrices is ~9·10⁷ multiply-adds, a sparse one ~10⁴. Also (HexSmith, `docs/related_work.md`)
supplying `T = U·A` as part of the certificate replaces the triple product `U·A·V` by two products.

## Deliverables
1. `scripts/export_snf_sparse.py`: `certs/*.txt` (dense text; blocks `A U V D [Uinv Vinv]`, see
   `scripts/export_snf.py` for the parser — reuse it) → Lean module with **sparse row lists**
   (`List (List (Nat × Int))`, columns strictly increasing, no zero values) for `A, U, V, Uinv, Vinv, T = U·A`
   and the diagonal `D` (list). Generated files go to `SNFCert/Data/Sparse/<Name>.lean`
   (`set_option maxHeartbeats 0`; keep each file < 3 MB — S₆ dense data would be 350 k numbers, sparse is tiny).
   Python-side sanity asserts are welcome but untrusted.
2. `SNFCert/Sparse/Defs.lean` + `SNFCert/Sparse/Soundness.lean`:
   * `SparseMat.toMat (m n) (rows) : Matrix (Fin m) (Fin n) ℤ` with a spec lemma (entry `(i,j)` = sum of the
     values stored at column `j` of row `i`), a `WF m n` predicate (sorted, in range, nonzero) that is `Bool`-checkable;
   * structurally recursive, kernel-friendly sparse product (merge-based row combination, no well-founded
     recursion, no `Array`, no `partial`) and its theorem `toMat (mulS X Y) = toMat X * toMat Y` under `WF`;
   * `SparseCertificate.check : Bool` (shapes/WF, `U·A = T`, `T·V = D`, `U·Uinv = I`, `V·Vinv = I`,
     `D` diagonal) and `SparseCertificate.sound` reducing to the existing `Certificate.check_spec` /
     `cokerEquivFreeTorsion` (do **not** change those).
3. Instances `SNFCert/SparseInstances.lean`: S₃, S₄, C₂×S₃, A₅, D₅, D₇, S₅, S₆: `check = true` by `decide +kernel`
   (prove conjuncts separately and assemble; see CLAUDE.md), plus for each the invariants
   (`freeRank`, `torsionInvariants`) and the resulting group statement. Known answers: S₃ ℤ/2; S₄ (ℤ/2)³;
   C₂×S₃ (ℤ/2)⁵×ℤ/4; A₅ (ℤ/2)³; D₅ (ℤ/2)²; D₇ (ℤ/2)²×ℤ/4; S₅ (ℤ/2)⁶×ℤ/4; S₆ (ℤ/2)³¹×(ℤ/4)³×ℤ/8.
   For the larger ones a statement through `Π i : Fin L.length, ZMod (L.get i)` with `L = torsionInvariants …` is fine.
4. `docs/reports/C1_fast_checker.md`: table old-vs-new kernel times per certificate (use
   `python3 scripts/timeit.py`), what you tried (including what did not help), design rationale, and a
   precise list of what is trusted (the `WF`/`toMat` glue and the exporter output).
5. Extend `SNFCert/Axioms.lean` (new theorems) and keep `lake build` green.

## Acceptance criteria
* `lake build` passes; no `sorry`; no `native_decide`; axioms only `propext, Classical.choice, Quot.sound`.
* Kernel time (file total minus ~4 s import) ≤ 5 s for S₄ and C₂×S₃, ≤ 60 s for S₆.
* Existing statements and files untouched (except root import line, Axioms.lean additions).
* Negative test: a corrupted certificate (change one entry) makes `check` evaluate to `false` (prove it by
  `decide +kernel`, e.g. `S4cert_corrupt.check = false`).

## Ideas, in order of expected payoff (profile before believing any of this)
1. Sparsity (above). 2. `T = U·A` supplied. 3. Emit integers as `Int.ofNat k` / `Int.negSucc k` literals if
instance unfolding of `-1` shows up as a cost. 4. Compare rows by structural list equality after normalising
(sorted, zero-free). 5. Check `Uinv`, `Vinv` products against the identity row by row. 6. If Nat is faster than Int
in the kernel (GMP-accelerated `Nat` ops), try a sign-split encoding — only if profiling says so.

## Stop conditions
Stop and write the report when the acceptance criteria hold, or after ≈ 4 h wall-clock, or if blocked > 45 min
on one issue (describe it in the report). Do not spend effort on S₇/S₈.
