# F4 — `#bc_cert` and `#bc_auto` (glue of L1, L3/L4, L2/L5)

Branch `claude/f4-bc-cert-auto-c901f0`. Written by Claude (AI-assisted); the `REVIEW:` statements are for the student. Design: `docs/design/library.md` §7, §9;
`docs/design/decisions.md`. Labels: MEASURED = a command I ran in this session; NOT VERIFIED = not run.

## Summary (10 lines)
1. `#bc_cert group "g.txt" n 2 cert "c.txt" [dense] as T` — the user supplies a `GROUP 1` table and an SNF certificate; the command adds `T.table`, `T.isGroup` (kernel-decided group axioms) and `T : Nonempty (BCModel n (FinGroupTable.enum T.table T.isGroup) ≃+ (Fin f → ℤ) × Π i : Fin L.length, ZMod (L.get i))`, by applying `bc_table_sparse` (default, C1 sparse checker) or `bc_table_dense` with `of_decide_eq_true (Eq.refl true)` hypotheses — no tactic, no `native_decide`, no axiom (`#print axioms` = the three standard ones for every generated theorem, printed in `TestBCCmd.lean`, seen by the CI gate).
2. The kernel itself checks: group axioms, `|relationRows| = m`, `|symbols| = k`, **`A = denseRows k (relationRows n)`** (computed from the user's table), the SNF identities, and that `f`, `L` are read off `D`. The file's `A` is not in the statement.
3. `#bc_auto group "g.txt" n 2 [via julia|python] [check] as T` — oracle mode. **Key insight implemented**: the model's matrix (`relationRows`, 26×11 for S₃) differs from Julia's `bc_direct` (24×11) and from Theorem 5.2 (10×7), so the oracle never runs Burnside code: Lean computes `relationRows` itself (interpreter), writes it to a text input, calls an SNF producer (`scripts/julia/snf_oracle.jl`: Oscar `snf_with_transform`; fallback `scripts/snf_py.py`), reads the `CERT 1` answer and goes through the same kernel-checked back end (`addBcDecls`).
4. Cache `<cacheDir>/<label>_n<n>_<hash>.{in,cert}` keyed by the *text of the input matrix*; `.in` is compared on every hit (tested with a tampered `.in`); the cached certificate is re-verified by the kernel on every use. `check` (or `set_option snfCert.offline true`) starts no process at all (tested with a deliberately nonexistent producer and an empty cache).
5. Readers: `SNFCert/Cert/GroupFile.lean` (`GROUP 1`, syntax + consistency of `permutations`/`generators`, readable group-axiom diagnosis); `Parse.lean` accepts the `CERT 1` version line (other `CERT k` are errors; `CERT 1` requires one certificate with the six blocks in order); legacy files still parse (checked: `S3.legacy.cert`, and the L1 tests still pass inside `lake build`).
6. Tests: `SNFCert/Lib/TestBCCmd.lean` (in `lake build`, 11 s): 5 positive theorems (both designs, both formats, cache hit), about 25 `#guard_msgs` negative cases (wrong group, wrong `n`, tampered A/U/D, truncated/ill-ordered/unknown-version certificates, truncated/unknown-version/missing/non-associative group files, 5 cases where only the **kernel** can reject (`precheck false`), missing cache in `check`, tampered cache, missing producers) and "no declaration remains" checks. Golden files: `tests/golden/` (+ `make_negatives.py`).
7. Measured limit of the generic kernel check `A = relationRows` (python producer): C₃ 0.08 s, S₃ 0.6 s, D₅ 3 s, A₄ 6 s, C₂×S₃ 15 s, D₈ (|G|=16, 268×104) 98 s at 14 GB peak; **D₁₀ (|G|=20, 451×137) and S₄ (|G|=24, 542×107): the kernel fails with `deep recursion`** (≈ 15 GB / 11 GB peak, S₄ after ≈ 24 min). The SNF producers and the interpreter are not the limit (S₄: matrix in 11 s, python SNF 4 s). S₄ needs the staged machinery of `BC/Stage*`, not wired to these commands.
8. Real Julia/OSCAR run through Lean: S₃ certificate produced in 13.8 s wall (mostly Oscar start-up) and verified (`#bc_auto … via julia`, MISS then HIT); `DYLD_LIBRARY_PATH`/`LD_LIBRARY_PATH` are removed for the Julia child only. Needs the juliaup/depot workaround of `L2L5_julia_oracle.md` in this sandbox.
9. Docs: `docs/guide/library/tutorial_U2.md` (Spanish), `TRUST.md` §3b (nothing from Julia/Python is trusted), `docs/spec/formats.md` (F4 addendum: the input matrix format and the readers).
10. Not verified: see the last section (editor/LSP, cold build, other Julia setups, other element orders, `n ≥ 3`).

## Exact statements (all `REVIEW:`; docstrings in `SNFCert/Lib/BCCert.lean`)
```lean
theorem bc_table_sparse (T : FinGroupTable) (hT : T.IsGroupTab) (n m k f : ℕ) (L : List ℕ)
    (A U V Ui Vi Tm : SparseMat) (d : List ℤ)
    (hm : (T.toGTab.relationRows n).length = m) (hk : (T.toGTab.symbols n).length = k)
    (hA : SparseMat.toDense m k A = denseRows k (T.toGTab.relationRows n))
    (h1 … h5 : the five checks of ⟨A,U,V,Ui,Vi,Tm,d⟩ : SparseCertificate m k)
    (hf : freeRank (diagEntry (SparseMat.toMat m k (diagS m d))) = f)
    (hL : torsionInvariants (diagEntry (SparseMat.toMat m k (diagS m d))) = L) :
    Nonempty (BCModel n (enum T hT) ≃+ (Fin f → ℤ) × Π i : Fin L.length, ZMod (L.get i))
theorem bc_table_dense …   -- the same with dense `A U V D Ui Vi`: U·A·V = D, U·Uinv = 1, V·Vinv = 1, IsDiagRect
```
Proofs: `bc_of_table_data` (dense) and `bc_of_sparse_check_inv` after `rw [← enum_tab]` (sparse); no new mathematics, no existing statement changed.
Command statements: `#bc_cert` / `#bc_auto` docstrings (they describe the three declarations). The generated `T` mentions only: the table of the group file, `n`, and `f`, `L` (checked against `D`).

## Edits to existing files (additions or visibility only)
* `Cert/Parse.lean`: `versionLine`, `CERT 1` handling in `parseBlocks`/`parseCert` (no statement; L1 tests unchanged).
* `Cert/Cmd.lean`: `private` removed from the helper `def`s (`intE`, `sparseE`, `kernelDecide`, `applyDecide`, `precheck`, …) so `BCCert` can reuse them. No body changed.
* `lakefile.toml`, `SNFCert.lean`: new modules registered (`Cert.GroupFile` in Core; `Lib.BCCert`, `Lib.BCAuto` in BC; `Lib.TestBCCmd` in Audit). `scripts/layers_known.txt`: unchanged (no new layer violation).

## Measurements (all MEASURED; one run each; machine shared with R9's builds, so wall times are noisy; kernel times from `snfCert.verbose`)
| group | \|G\| | A | interpreter | python SNF | kernel (main theorem) | peak RSS of the Lean process |
|---|---|---|---|---|---|---|
| C₃ | 3 | 4×5 | 7 ms | 0.1 s | 75 ms | 7.1 GB |
| S₃ | 6 | 26×11 | 39 ms | 0.2 s | 628 ms (408 ms on a quiet box) | – |
| D₅ | 10 | 74×24 | 145 ms | 0.1 s | 3.0 s | 7.1 GB |
| A₄ | 12 | 121×35 | 291 ms | 0.1 s | 6.1 s | 8.2 GB |
| C₂×S₃ | 12 | 163×68 | 0.7 s | 0.2 s | 14.8 s | 11.0 GB |
| D₈ | 16 | 268×104 | 2.9 s | 0.6 s | 97.8 s | 14.4 GB |
| D₁₀ | 20 | 451×137 | 8.3 s | 2.3 s | kernel `deep recursion` | 14.9 GB |
| S₄ | 24 | 542×107 | 11.3 s | 3.9 s | kernel `deep recursion` (first check, `\|relationRows\| = m`) | 11.4 GB |
Results (free rank, torsion) obtained: C₃ → ℤ; S₃ → ℤ/2; D₅ → (ℤ/2)²; A₄ → ℤ; C₂×S₃ → (ℤ/2)⁵×ℤ/4 (= the existing `BC2_C2S3`); D₈ → (ℤ/2)⁶×ℤ/8. S₃ also verified with Julia/OSCAR as producer (13.8 s wall) and via the golden `CERT 1` certificates of Julia.
Note the RSS includes ≈ 6.5 GB of file-backed Mathlib pages (`L3L4_generic_bc.md`). The S₄ line is the cost of a failed run, not a measurement of a successful one.
Sparse vs dense kernel design for S₃: both pass (`TestBCCmd`); I did not time dense on larger groups (L1 found it unusable beyond S₄ for A alone).

## What the student should review
1. `bc_table_sparse` / `bc_table_dense` statements (above) and the two command docstrings. 2. That `T.table` (printed by `#print T.table`) is the table of the group intended: element 0 is the identity, order of rows = order of elements.
3. The decision that `permutations`/`generators` are parsed but unused (the model's relation (C) ranges over all elements).

## What I did not verify / known limits
* Editor/LSP: not run in VS Code; the commands run under `lake env lean` and `lake build` only. Lake does not track the `.group`/`.cert` files as build inputs.
* Julia: only Julia 1.12.4 + the Oscar of `~/Groups/bc` with the temporary depot of L2/L5 (plain `julia` via juliaup fails inside this sandbox: lock file). `auto` mode falls back to Python with a warning; I tested the fallback with a nonexistent Julia.
* `n ≥ 3` was only exercised in the shape pre-check (S₃, `n = 3` gives a 50×18 matrix; not certified). 0-row or 0-column matrices are rejected (formats require positive dimensions).
* No timeout for producers (macOS has no `timeout`; `IO.Process` has none); a hung Julia hangs the command.
* `check` guarantees "no process started" by construction of `elabBcAuto` (the code path never reaches `produceCert`); there is no sandbox.
* The cache key is the text of the input matrix, not the producer or its version (any certificate is re-verified, so this is a convenience, not a trust issue).
* No cold `lake build` of the whole project was timed by me; `bash scripts/ci.sh` result is in the PR description.
* Independence of the result from the element order of the table is still open (C9 T4).
* `Julia certify.jl` (Theorem 5.2) remains a separate comparison path; its matrices cannot be used with `#bc_cert` (different matrix). Documented in the tutorial and `TRUST.md` §3b.
* Message text of the kernel rejection (`(kernel) application type mismatch`) is pinned in `TestBCCmd.lean`; a Lean update may change it.

## Reproduce
```bash
lake build SNFCert.Lib.TestBCCmd                  # tests (needs the BC stack built)
bash scripts/test_bc_oracle.sh python             # real producer end to end (julia: set SNFCERT_JULIA, SNFCERT_JULIA_PROJECT, JULIA_DEPOT_PATH)
python3 tests/golden/make_negatives.py            # regenerate the negative fixtures from S3.cert
```
