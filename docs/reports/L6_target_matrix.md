# L6 — `#snf_cert … target <term>` and `strict` (branch `claude/l6-target-matrix-dcad9e`)

Labels: **PROVED** = a Lean theorem, kernel-checked in this tree; **MEASURED** = run on this machine (macOS, shared); **READ** = by inspection; **NOT DONE**.
AI-written (Claude Sonnet 5.5); the new statements carry `REVIEW:` docstrings and need the student's read.

## 0. The problem (audit `GPT_audit_library.md` §1, fix #1 and #8)

`#snf_cert "f" as T` adds `Nonempty (Coker A ≃+ …)` with `A` **read from the file**. A producer that replaces the whole certificate by a
coherent certificate of another matrix gets a true theorem about that other matrix, and there was no way to say «the matrix I care about is `M`».

## 1. What was added

| piece | where | status |
|---|---|---|
| `sparse_group_target`, `dense_group_target` (target `M : Matrix (Fin m) (Fin n) ℤ`) | `SNFCert/Cert/Target.lean` | PROVED (build green, axioms standard) |
| `sparse_group_list`, `dense_group_list` (target a dense `List (List ℤ)` with `WF m n`) | same | PROVED |
| `SmithDiag`, `torsionInvariants_isChain`, `strictify` | same | PROVED |
| syntax `#snf_cert "f" [block …] [dense] [strict] [target <term>] as name` and its elaborator | `SNFCert/Cert/Cmd.lean` | MEASURED by `Cert/TestTarget.lean` |
| tests | `SNFCert/Cert/TestTarget.lean`, `SNFCert/Cert/testdata/target_*.txt` (made by `scripts/cert_make_target_tests.py`) | MEASURED |

Design choices (read the `REVIEW:` docstrings):

* **Same command, optional clauses.** `target` and `strict` are optional clauses of `#snf_cert`; without them nothing changes (the 40-odd pinned messages of `Cert/TestNegative.lean`
  are untouched and still pass). The existing protected statements (`coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`, `Certificate.check`, `Certificate.sound`, `S3_group`, `S4_group`, `C2S3_group`) and the
  L1 lemmas `sparse_group`/`dense_group` are unchanged; the new lemmas are one-line applications of them (`subst`; `exact`).
* **Pattern of F4.** The target is an *argument* of the lemma; the file's `A` occurs only in hypotheses `hM : SparseMat.toMat m n A = M` (resp. `toMat m n A = M`), proved by `of_decide_eq_true (Eq.refl true)`
  (what `decide +kernel` produces; `addDecl`, no tactic, no `native_decide`, no new axiom). The conclusion is `Nonempty (Coker M ≃+ …)`: the generated statement is literally about the user's term (tested by `example … := R_t_def`).
* **Target forms.** `Matrix (Fin m) (Fin n) ℤ` (dimensions read off the type) or `List (List ℤ)` (dimensions = shape of the list; a kernel-checked `WF m n` makes them honest, so a ragged list is rejected).
  Sparse rows: write `SparseMat.toMat m n rows` (it is a matrix). A bare `SparseMat` term is not accepted as such because the number of columns of sparse rows is not part of the data.
* **Shape.** `toMat`/`SparseMat.toMat` pad and truncate, so equality of entries alone could hold for a certificate of a different size. Hence the kernel additionally checks the exact shape of the file's `A`
  (sparse: `checkShape`, already part of the certificate; dense: new hypothesis `WF m n A`). Tested with a truncated and a zero-padded target (sparse and dense).
* **Messages.** With the default `snfCert.precheck true` the elaborator evaluates the target (`Lean.Kernel.whnf`, no `unsafe`, no compiled code; the CI forbids `unsafe` declarations) and reports
  `the certificate is not for the target matrix: first differing entry (i,j): the certificate's A has a, the target has b`, or the dimensions, or a ragged list. If that evaluation fails the command warns and lets the kernel decide.
  With `precheck false` the kernel rejects, and the message names the failed check (`the matrix of the certificate file equals the TARGET matrix (entry by entry)`, `the certificate's A has exactly m rows of n entries`, …).
* **Strict mode** (audit fix #8). `strict` adds one kernel-checked hypothesis `SmithDiag d` (`IsChain d ∧ ∀ j, 0 ≤ d j`, where `IsChain` and the instance are the existing ones of `Checker.lean`, the same as `checkSmith` uses) and changes the conclusion to
  `Nonempty (…) ∧ List.IsChain (· ∣ ·) T`. The chain property of `T` is **PROVED** (`torsionInvariants_isChain`): the filtered `|dⱼ|` of a divisibility chain remain a chain, hence `T` is the canonical list of invariant factors (the divisibility property fixes it uniquely, which is the textbook uniqueness theorem and is NOT proved here).
  The non-negativity (and `checkSmith` itself, which only has the chain) is not reflected in the conclusion, because `|dⱼ|` is used anyway; it is a format strictness. Default behaviour is unchanged.

## 2. Tests (`SNFCert/Cert/TestTarget.lean`, `#guard_msgs`-pinned)

All data files are *valid* certificates; only the target is different. MEASURED: file elaborates in ≈ 6 s.

* positive: S₃ (10×7) with target `SparseMat.toMat 10 7 Data.Sparse.S3.A` (the exporter pipeline's matrix), sparse and dense; S₃ as a 10×7 dense list literal, sparse and dense; a 2×3 matrix as `!![…]`, as a `def`, as a list, sparse and dense;
  `#print axioms` of 8 of them: `[propext, Classical.choice, Quot.sound]` only; `example`s that the statements are about `SparseMat.toMat 10 7 Data.Sparse.S3.A`, `Rm`, `toMat 2 3 [[…]]`.
* default options, rejected with a precise message: valid certificate of another 2×3 matrix (sparse and dense routes); same matrix with one entry changed (matrix and list target; the S₃ matrix with entry (3,2) changed → 7, and with entry (0,0)
  shifted by 6); wrong dimensions (10×7 file vs 2×3 target; 2×3 file vs 3×3 target; vs 2×2 target); ragged target list. After a rejection the name is not declared.
* `precheck false`: the kernel rejects every one of the above (sparse, dense, matrix, list), including a truncated target (entries agree, shape check rejects) and zero-padded target; message names the failing check.
* strict: `diag(2,3)` and `diag(-2,4)` are accepted by default and rejected by `strict` (sparse and dense); `diag(2,4)`, the 2×3 matrix and S₃ pass `strict`, `#print axioms` standard, and
  `example : Nonempty (…) ∧ List.IsChain (· ∣ ·) [2, 6] := R_ts`.

## 3. Cost (MEASURED)

MEASURED, S₄ (54×32, sparse design, `certs/snf_certificates.txt` block `S_4`, target `SparseMat.toMat 54 32 Data.Sparse.S4.A`, `snfCert.verbose true`, shared machine under load 7–38):
per-hypothesis kernel times in the profiling run: target equality 1515 ms, shape 72 ms, U·A = T 178 ms, T·V = D 66 ms, U·Uinv = 1 187 ms; elaborator-side (pre-check incl. evaluating the target with `Kernel.whnf`, term construction) 2.9 s versus 13 ms without `target`.
So the target check itself is cheap (≈ 1.5 s kernel + ≈ 3 s elaborator at 54×32). The wall-clock of the whole file was 84 s (and 301 s for a file with the plain and the target command, run while the machine was heavily loaded); I did NOT separate import time, the profiling pass (`verbose` doubles kernel work) and the final `addDecl`, so I make no claim about the end-to-end overhead beyond the figures above. Dense design and S₆ with `target`: not measured.

## 4. Not done / limits (NOT DONE)

* The **trust is relative to the target you wrote**: `target` closes the gap «the file decides the matrix»; it does not say the matrix is the relation matrix of `BC_n(G)` (that is `#bc_cert`/`#bc_auto`, where the matrix comes from the model) and
  it does not protect against writing the wrong target — read the printed statement.
* `target` for `#bc_cert`/`#bc_auto` is not needed (F4 already fixes the model's matrix).
* No sparse-row term of type `SparseMat` as target without `SparseMat.toMat m n` (see above).
* The target is evaluated in the elaborator with the kernel's `whnf` for the message only; very large targets (hundreds of rows defined by heavy computation) may make that evaluation slow; `set_option snfCert.precheck false` does NOT avoid this evaluation (A6, audit 2: `elabTarget` still runs `kRows`; the flag only skips the comparison with the file and some warnings), so such a target stays slow either way; the kernel evaluates it once more in the proof.
* Free variables / `variable`s of the section in the target term are not supported (the declaration would be rejected).
* The audit's other fixes (#2 Lake dependency on certificate files, #3 `colOf`, #5, #6 cache published only after validation, #7 empty matrices in the format, #9, #10) are NOT touched here.
* Uniqueness of the invariant-factor list given the chain property (so that «canonical» is a theorem and not a remark) is NOT proved.

## 5. Gate results

MEASURED, `bash scripts/ci.sh` on this branch (commit before the docs, machine heavily loaded by other jobs): PASS lake build (4711 s, wall clock under load, includes building the whole tree from the cloned Mathlib cache), PASS forbidden tokens, PASS axioms gate (81 s), PASS python suites (23 s), PASS layer check (6 known violations, 0 new); `CI: ALL GATES PASSED`.


## Addendum (A6, audit 2 finding 3)
A target may no longer bring axioms: the elaborated term is scanned (`checkTargetAxioms`, `Cert/Cmd.lean`) and rejected if it depends transitively on anything but `propext`, `Classical.choice`, `Quot.sound` (`sorryAx`, user axioms, `Lean.ofReduceBool`, also through a `def`; independent of `precheck`). Tests: `TestTarget.lean` §5. Report: `docs/reports/A6_audit2_fixes.md`.
