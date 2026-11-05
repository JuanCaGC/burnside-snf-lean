# L1 — `#snf_cert "cert.txt" as myThm` (spike S1 + phase F2 of `docs/design/library.md`)

Branch `claude/gracious-feynman-fvt7ak`. New files only: `SNFCert/Cert/{Parse,Lemmas,Cmd}.lean`, tests
`SNFCert/Cert/Test{Small,S5,S6,Negative}.lean`, 22 small data files in `SNFCert/Cert/testdata/`,
`scripts/cert_make_negatives.py` (regenerates them). Not imported by the root, `lakefile.toml` untouched; every module
builds with `lake build SNFCert.Cert.<Module>` (Lake accepts a module under a lib's root prefix even if the root does not import it).

## Summary (10 lines)
1. `#snf_cert "certs/c2s3_certificate.txt" as C2S3_group` reads the text file at elaboration time, parses it (same rules and header checks as `scripts/export_snf.py`), and adds `theorem C2S3_group : Nonempty (Coker (SparseMat.toMat 59 42 A) ≃+ (Fin 0 → ℤ) × Π i : Fin [2,2,2,2,2,4].length, ZMod ([2,2,2,2,2,4].get i))` with `A` the literal matrix of the file.
2. No tactic script: the command builds `Expr`s directly (`Int.ofNat/negSucc` with raw numerals) and applies `SNFCert.Cert.sparse_group` to them; each hypothesis is `of_decide_eq_true (Eq.refl true)` (what `decide +kernel` produces) and `addDecl` makes the **kernel** evaluate it. No `sorry`, `native_decide` or axiom; `#print axioms` = `propext, Classical.choice, Quot.sound` for all generated theorems (guarded in the tests).
3. Both designs were built and measured. **(b) sparse** (default): the elaborator converts to sparse rows, computes `T = U·A`, kernel runs the C1 sparse checker. **(a) dense** (`... dense as name`): dense `List (List ℤ)`, kernel multiplies Mathlib matrices (the `Certificate.check` conjuncts).
4. (b) reaches **S₆ (591×259) in 27.5 s wall (≈ 20 s net of the 7.9 s import), 2.0 GB private memory**; S₃ … S₅ in 0.0 / 0.2 / 1.2 / 3.0 s net. (a) handles S₃ (1 s) but S₄ takes 92 s / 9.7 GB and C₂×S₃, S₅ were killed above 10–13 GB: **the dense design cannot go beyond S₄ on this box.**
5. A missing `Uinv`/`Vinv` (as in `snf_certificates.txt`) is computed by the elaborator (exact Gauss–Jordan over ℚ) and re-checked by the kernel, so `certs/snf_certificates.txt` works as is. Files with several blocks: `block "S_4"` (title prefix) or `block 1`.
6. A corrupted file never yields a *false* theorem (precisely: the kernel checks the obligations of the **selected block** of the file; a coherent certificate for a different matrix yields a true theorem about that other matrix; independent audit `GPT_audit_library.md` §1): 23 corrupted/malformed-file cases with default options, plus 14 cases (7 corruptions × both designs) with `precheck false` where the **kernel** must reject, are pinned with `#guard_msgs` in `TestNegative.lean`; the message names the first differing entry or the failing kernel check, and a rejected command leaves no declaration behind.
7. Cross-check with the Python pipeline: for S₃, S₄, C₂×S₃, S₅, S₆ the generated statement is accepted by `exact` as a statement about `Data.Sparse.X.A` (the matrix produced by `export_snf_sparse.py`), so the Lean parser and the Python exporter read the same `A`.
8. What the user trusts: kernel + Mathlib, the `REVIEW:`'d meaning of `SparseMat.toMat`/`Coker`/`freeRank`/`torsionInvariants`, and **reading the printed statement** (the parser/`denseToSparse` are NOT in the trust base for the proof, only for "this `A` is the one in my file"). Python, Julia/OSCAR and the file format are out of the base. Still open: that `A` is the relation matrix of `BC_n(G)` (Task C2).
9. Limits: Lake does not know the cert file is an input (editing it does not trigger a rebuild); paths resolve against the working directory, then the Lean file's directory; the editor server and `IO.Process` (oracle calls) were not tested (that is spike S2).
10. Not done: `cert v1` header/version line, sparse text format, `#bc_cert`; readable `-1` in the statement (it prints `Int.negSucc 0`).

## 1. Usage
```lean
import SNFCert.Cert.Cmd
#snf_cert "certs/c2s3_certificate.txt" as C2S3_group                     -- sparse design (b)
#snf_cert "certs/snf_certificates.txt" block "S_4" as S4_group           -- file with several blocks (title prefix, or 0-based index)
#snf_cert "certs/snf_certificates.txt" block "S_3" dense as S3_dense     -- design (a)
set_option snfCert.precheck false   -- no elaborator-side check: the kernel alone must reject a bad file (tests)
set_option snfCert.verbose true     -- phases and per-hypothesis kernel times (this mode runs the kernel twice)
```
`info` message on success: `#snf_cert: C2S3_group : 59×42, free rank 0, torsion [2, 2, 2, 2, 2, 4]`.

## 2. The exact statement (`REVIEW:`; docstrings in `Lemmas.lean` and on the `syntax` in `Cmd.lean`)
Let `A` be the `m × n` matrix of the block (rows parsed from the text; `m`, `n` are the real numbers of rows/columns, and the header was checked against them),
`d` the diagonal of the block's `D`, `f = #{j < n | d_j = 0}` (`d_j := 0` for `j ≥ m`), `T = [|d_j| : |d_j| > 1]` in order. The command adds

```lean
theorem name :
  Nonempty (Coker (SparseMat.toMat m n A') ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i))   -- (b), A' = non-zero (col, value) pairs of each row
theorem name :
  Nonempty (Coker (toMat m n A)            ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i))   -- (a), A = dense List (List ℤ)
```
* The type is *computed as the conclusion of* `sparse_group m n f T A U V Ui Vi Tm d h₁…h₅ hf hT` (resp. `dense_group …`) *instantiated*, so the matrix in the statement and the matrix that was checked are one term by construction — the file cannot make the proof talk about another matrix than the statement.
* `f` and `T` are literals computed by the elaborator from `D`; they are not trusted: `hf : freeRank (diagEntry (toMat m n (diagS m d))) = f` and `hT : torsionInvariants … = T` are kernel-evaluated hypotheses (a wrong `f`/`T` gives "the kernel rejected the check …"). Nothing in the statement is a number that the file merely claims: `m,n` come from the data, `A` is the data, `f,T` are checked against `D`, which is checked against `U·A·V`.
* `sparse_group` uses `SparseCertificate.sound` (C1), `dense_group` uses `Certificate.sound` — both unchanged.
* The meaning of `SparseMat.toMat` is the C1 one (entry `(i,j)` = sum of the values stored at column `j` of row `i`); `denseToSparse` drops zeros and records column indices, so `A'` and the dense text agree entry by entry (this is the one elaborator step that the *reader* must believe by looking at the statement; it is cross-validated by the Python exporter in `TestSmall/S5/S6`).

## 3. Measurements (this container: 4 cores, ≈ 3× slower than the Mac; one run each, `scripts/memprof.py`)
Baseline `import SNFCert.Cert.Cmd` only: 7.9 s wall, 0.48 GB private (peakRSS 8 GB is the memory-mapped Mathlib, file-backed). "net" = wall − 7.9 s.

| cert (m×n) | (b) sparse wall | net | of which parse / build / kernel | private mem | (a) dense |
|---|---|---|---|---|---|
| S₃ (10×7) | 7.9 s | 0 | 0.01 / 0.01 / 0.13 s | 0.49 GB | 8.9 s (kernel 1.0 s), 0.57 GB |
| S₄ (54×32) | 8.1 s | 0.2 s | 0.05 / 0.01 / 0.78 s | 0.55 GB | **98.6 s** (kernel 91.7 s), **9.7 GB** |
| C₂×S₃ (59×42) | 9.1 s | 1.2 s | 0.03 / 0.02 / 0.75 s | 0.59 GB | **killed by OOM** (> 13 GB after 150 s) |
| S₅ (142×68) | 10.9 s | 3.0 s | 0.13 / 0.05 / 2.9 s | 0.73 GB | killed at my 10 GB cap after 106 s |
| S₆ (591×259) | 27.5 s | 19.6 s | 2.0 / 0.65 / 18.0 s | 2.04 GB | not attempted (S₅ already fails) |

(An earlier C₂×S₃ sparse run showed 17 s wall; the repeat gave 9.1 s — file-cache noise on this box. The dense runs are one-off, not repeated.)
Per-hypothesis kernel times for S₆ (verbose mode, own kernel run each): shape 1.5 s, `U·A=T` 3.6 s, `T·V=D` 0.8 s, `U·Uinv=1` 5.7 s, `V·Vinv=1` 0.8 s, `f` 1.7 s, `T` 1.7 s (they sum to ≈ 16 s; C1 reported 11.6 s net for the first five on the same box with the data as constants — here the data are inline literals and the two invariants hypotheses are included). Time is dominated by the kernel, as in C1; the parser (an interpreted `Array` loop) costs 2 s for the 2.2 MB S₆ file.

**Design comparison.** (b) wins by 2–3 orders of magnitude and is the only one that reaches S₅/S₆; it is the default. (a) is kept because it needs no sparse machinery in the trust chain (only `toMat` and `Certificate.check`) and is useful as an independent second checker on small inputs (S₃ in the tests). A possible third design — dense *statement* but sparse proof via `Sparse.check_of_dense` (R1) — was not built: its `toDense` equality costs one `getD` walk per cell (≈ 150 k cells for S₆), which I expect to be the new bottleneck; not measured.

## 4. Negative tests (`TestNegative.lean`, all pass)
All files are `S_3` (10×7) with one thing wrong (`scripts/cert_make_negatives.py`). Default options (pre-check on) — message quoted from the test:
| corruption | message (abridged) |
|---|---|
| `A` + e₀₀ | `U·A·V ≠ D (first difference at entry (0,0): left side has 0, right side has 1)` |
| `U` + e₃₃ | `U·A·V ≠ D (first difference at entry (3,2) …)` |
| `D₆₆` = 3 (claims ℤ/3) | `U·A·V ≠ D (first difference at entry (6,6): left side has 2, right side has 3)` |
| `D₀₁` ≠ 0 / consistent non-diagonal `D'` (`A' = Uinv D' Vinv`) | `D is not diagonal (entry (0,1) = 1)` |
| `Uinv`, `Vinv` | `U·Uinv ≠ 1 …`, `V·Vinv ≠ 1 …` |
| `U` row doubled, no `Uinv` | `Uinv absent and U is not invertible over ℤ` |
| truncated block / V with 3 rows / blank line / row of integers after a short header | `matrix V has fewer than 7 rows (file ends at line 27)`, `matrix V, row 3: not a list of integers: \`D (10 x 7)\``, `unexpected blank line …`, `unexpected row of integers … (a header says fewer rows than the file has?)` |
| `A (10 x 8)` header / `A (9 x 7)` / `U` 9×9 | `row 0: has 7 entries, header … says 8`, as above, `U is 9 x 9, expected 10 x 10 (A is 10 x 7)` |
| duplicate `A`, missing `D`, non-integer entry, no title, 2 blocks without `block`, empty file, missing file, unknown block | one line each, with line numbers |

With `set_option snfCert.precheck false in` the elaborator does no check and the **kernel** rejects, in both designs: `the kernel rejected the check \`T·V = D\`` (sparse; `U·A = T` holds because `T` is computed from the corrupted `U`/`A`), `U·A·V = D` (dense), `U·Uinv = 1`, `V·Vinv = 1`, and for the consistent non-diagonal `D'` in the dense design `D is diagonal` (only that conjunct fails). A failed command restores the environment (from the source of `Lean/AddDecl.lean`, `addDecl` adds a failed theorem as an *axiom* before re-raising — §5 — so without the restore the name would stay declared; I did not test the unrestored behaviour, only that after the restore no name exists).

## 5. What did not work / surprises / found on the way
* **Dense design (a) does not scale** (numbers above); it is the pre-C1 situation (R1: 158 s / 251 s and 11–12 GB for the legacy dense instances). Not worth optimising.
* **`addDecl` of a failing theorem leaves an axiom** with that name (source of `Lean/AddDecl.lean`: `addAsAxiom` before re-raising) and, with `Elab.async` on, reports the failure asynchronously where `try … catch` does not see it. The command therefore runs `addDecl` with `Elab.async := false` and restores the environment on failure; the failing hypothesis is then located by re-adding each hypothesis as a temporary theorem (extra kernel work only on the failure path). Tested by the "no trace" check at the end of `TestNegative.lean`.
* **Sparse design ignores off-diagonal `D`.** The sparse kernel check only ever sees `diag d`, so a file whose `D` has an off-diagonal entry would be accepted if the elaborator just took the diagonal (the resulting theorem is still true — it is about `A`, `U`, `V` which are checked — but the file would be silently inconsistent). The elaborator therefore rejects a non-diagonal `D` always in design (b); in (a) the kernel's `IsDiagRect` judges when `precheck` is off.
* `exact S6_group` against `Data.Sparse.S6.A` needs `maxRecDepth 100000` (unifying two 591-row literals); the generated theorem itself needs no option.
* A first version of `sparse_group` with `exact SparseCertificate.sound _ …` timed out in `whnf` (unifying the metavariable certificate with `diagS m d`); giving the certificate explicitly fixed it.
* Under `lake build` the Mathlib style linters fire on the tests (`#`-commands, long lines, command start column); the test files switch the relevant ones off. The syntax needs the spaces inside the atoms (`" as "`, `&" block "`) or the formatter prints `"file"as`.
* The statement prints integers as `Int.ofNat 1` / `Int.negSucc 0` (needed for speed, C1). A delaborator or `OfNat`-style literals for the statement would be more readable; not done.

## 6. What the user must trust (precisely)
1. Lean kernel, `Classical.choice`/`propext`/`Quot.sound`, Mathlib.
2. The meaning of the statement: `Coker`, `SparseMat.toMat` (resp. `toMat`), `freeRank`, `torsionInvariants` (all `REVIEW:`'d earlier) and the two lemmas in `Lemmas.lean` (their *proofs* are checked by Lean; their *statements* must be read once).
3. That the printed `A'` is the matrix of their file: parser + `denseToSparse` are untrusted code whose output is visible in the statement (`#check @name`/`#print`). Agreement with the Python exporter for S₃…S₆ is tested; it is not a proof for other files.
4. Not trusted: the file's `U`, `V`, `D`, `Uinv`, `Vinv` (all re-checked), the headers, Python/Julia/OSCAR, and the elaborator's pre-check, `T`, `f`, `T` lists.
5. Not covered: that `A` is the relation matrix of `BC_n(G)` of Tschinkel–Yang–Zhang (Task C2 / `BCModel`), and that the file was not swapped between reading and building (Lake does not track it, see below).

## 7. Not verified / limits
* Editor integration (VS Code server) and running from a different working directory than the project root were not tested; relative paths resolve against the working directory, then the directory of the Lean file (tested for the latter in `TestSmall`).
* Lake does not treat the certificate as a build input: after editing `certs/x.txt` a dependent module is not rebuilt until its `.lean` changes. (A fix needs `inputFile` facets in the lakefile, owned by the packaging session, or hashing the file into a `private def` in the generated declaration — not done.)
* `Uinv`/`Vinv` computation for a missing block uses `Rat` Gauss–Jordan in the interpreter; fine for 54×54 (S₄), untested beyond that.
* The formats `cert v1` (version line, `title`, sparse variant, mandatory `Uinv/Vinv`) of `library.md` §6 are not implemented: the command reads today's `certs/*.txt` format only.
* One run per measurement; no repeat statistics. The dense S₅/S₆ and the exact dense memory peaks beyond 10 GB were cut off by a watchdog.

## 8. Reproduce
```bash
bash scripts/cloud_bootstrap.sh
lake build SNFCert.Cert.TestNegative SNFCert.Cert.TestSmall SNFCert.Cert.TestS5 SNFCert.Cert.TestS6   # ≈ 1.5 min warm
python3 scripts/memprof.py 900 lake env lean SNFCert/Cert/TestS6.lean                                  # S₆ time/memory
python3 scripts/cert_make_negatives.py                                                                 # regenerate testdata
```
