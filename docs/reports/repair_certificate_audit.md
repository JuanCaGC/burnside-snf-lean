# repair_certificate_audit — repair and completion of the independent certificate audit

Date: 2 Dec 2026. Author of the work: an AI assistant (Claude), at the request of the project author. Nothing here was pushed; the work is committed together with this report (the first draft of the audit ran on HEAD `3cc42b9` plus uncommitted changes, which is the state recorded in `environment.txt`).
Everything in this report was produced by the commands of [section 9](#9-how-to-reproduce); the saved outputs are in
[`repair_certificate_audit_data/`](repair_certificate_audit_data/).

## 1. Summary

* **Confirmed** the three defects described in the reproducibility TODO of `paper/writeup.tex`, by running the unchanged scripts (section 3).
* **Repaired** `scripts/audit_reparse.py`: it now reads the integer forms that the exporters write (`Int.negSucc n = -(n+1)`, `Int.ofNat n = n`, plain and
  negative numerals, optional parentheses) with its own tokenizer, instead of failing on them; it covers dense and sparse Lean data and the text certificates;
  every unsupported or malformed input is an error with a position, never a silent skip.
* **Extended** it with exact integer arithmetic for both certificate kinds (`U·A·V = D` for dense; `U·A = T`, `T·V = diag(d)` and `U·A·V = diag(d)` for sparse),
  the invertibility witnesses, the sparse index and canonical-form checks, and a separate report of the extra Smith conditions (signs, divisibility).
* **Added** `scripts/test_audit_reparse.py` (42 tests, all pass) and single-entry mutation testing of every audited certificate.
* **Ran** the audit over the repository: 36 files, **38 certificate instances, all PASS**, which are **24 distinct certificates** (the same certificate is stored
  up to three times in different formats; section 6). **459 single-entry mutations, all rejected.** No failure and no reader error in the audited set.
* **Found** one dense certificate that the old script could never have reached: `SNFCert/Lib/Data/BCModelC3.lean` (it lives outside `SNFCert/Data/`).
* What this does **not** show: that any of these matrices presents the intended group `BC_n(G)`; nothing in this audit is a proof (section 10).

## 2. Repository review

| item | value |
|---|---|
| checkout | `/Users/juancagc/Final CAFM Lean`, branch `codex/review-statements-2026-11-11`, HEAD `3cc42b9` (82 commits behind `master` at `5ee6673`) |
| local state before the work | modified: `paper/writeup.tex` (the 432-line version that holds the TODO), `.DS_Store` files; untracked: `docs/reports/review_2026_11/`; **left untouched** except as stated in section 8 |
| tools used | Python 3.14.7 standard library only (`fractions.Fraction` for the exact inverse); no Julia, OSCAR, Lean or network |
| files changed by this work | `scripts/audit_reparse.py` (rewritten), `scripts/audit_reparse_ctor.py` (now a forwarding wrapper), `scripts/test_audit_reparse.py` (new), `docs/reports/repair_certificate_audit.md` and `docs/reports/repair_certificate_audit_data/` (new), and the reproducibility paragraph of `paper/writeup.tex` |
| not touched | any `SNFCert/**/*.lean`, any generated data file, any certificate, `scripts/ci.sh`, definitions, statements, axioms |

What the exporters produce (read from `scripts/export_snf.py`, `scripts/export_snf_sparse.py`, `SNFCert/Cert/Parse.lean`, `docs/spec/formats.md` and the generated files):

| format | producer | integer forms | matrices |
|---|---|---|---|
| text-v0 (`certs/*.txt`, `certs/dp/*.txt`, `data/crossmore/*.cert`) | Julia, `scripts/snf_py.py` | decimal, `-k` | `A U V D` (+ optional `Uinv Vinv`) |
| text-v1 (`CERT 1` header; fixtures and experiments only) | Julia, `certify.jl` | decimal, `-k` | exactly `A U V D Uinv Vinv` |
| lean-dense (`SNFCert/Data/{Snf,C2S3,BCModelS3}.lean`, `SNFCert/Lib/Data/BCModelC3.lean`) | `export_snf.py` (with `--ctor` for `Snf.lean`, `C2S3.lean`) | `k`, `-k`, or `Int.negSucc k` for negatives | `A U V D Uinv Vinv`, `mA nA` optional |
| lean-sparse (`SNFCert/Data/Sparse/*.lean`) | `export_snf_sparse.py` | `Int.ofNat k`, `Int.negSucc k` | `mA nA`, `A U V Uinv Vinv T` as `(column, value)` rows, `d` |

## 3. The problems, confirmed (not assumed)

Evidence: [`before_unchanged_scripts.txt`](repair_certificate_audit_data/before_unchanged_scripts.txt) (scripts taken from commit `3cc42b9`, hashes recorded).

1. **Integer reader.** The unchanged `audit_reparse.py` aborts with `ValueError: invalid literal for int() with base 10: 'Int.negSucc'` (exit status 1)
   after auditing `BCModelS3.lean` (plain `-1` numerals) it dies on `C2S3.lean`, the first file written with `export_snf.py --ctor`; the traceback is in the file. Confirmed.
   The C10 wrapper `audit_reparse_ctor.py` masks this by rewriting only `Int.negSucc k` in memory; it would also fail on `Int.ofNat k`, which the sparse exporter writes.
2. **Coverage.** The script iterates `SNFCert/Data/*.lean` non-recursively and parses only `List (List Int)` definitions. Verified: it reads 3 of the 15 Lean data modules
   (`BCModelS3`, `C2S3`, `Snf`: 4 namespaces) and never opens `SNFCert/Data/Sparse/*.lean` (11 files) nor `SNFCert/Lib/Data/BCModelC3.lean`. Sparse certificates are not covered at all,
   and no text certificate is audited unless a `NAME=file` pair is passed by hand. Confirmed, and broader than the TODO states (the C3 file).
3. **Reproducibility.** The earlier independent checks were in-memory adaptations that were not saved. There was no archived implementation or output. Confirmed;
   now replaced by `scripts/audit_reparse.py`, `scripts/test_audit_reparse.py` and the saved outputs.

Smaller defects of the old code, fixed by the rewrite: definitions that did not match its regex were ignored; a repeated or unsorted sparse column could not even be represented;
no check of `Uinv`/`Vinv` when absent; text certificates were compared with the Lean data but not audited themselves.

## 4. What the repaired reader admits

**Lean data modules.** Only `import`, `set_option`, `namespace … def … end`. Types `Nat`, `List Int`, `List (List Int)`, `List (List (Nat × Int))`.
Integers: `n`, `-n`, `Int.ofNat n`, `Int.negSucc n` (the value is `-(n+1)`), each optionally parenthesised. Comments (`--`, nested `/- -/`) are skipped.
Namespace `SNFCert.Data.X` must define exactly `A U V D Uinv Vinv` (optional `mA nA`, which must agree with the shape of `A`); `SNFCert.Data.Sparse.X` must define exactly
`mA nA A U V Uinv Vinv T d`. Anything else (a theorem, an extra or missing definition, a wrong type, a nested or unclosed namespace, a stray character) is an `AuditError` naming file and line.

**Text certificates.** Title `<token> n=<digits>; …`, headers `NAME (r x c)`, `r` rows of `c` integers separated by single spaces; `A U V D` required, `Uinv Vinv` optional; an optional first line
`CERT 1` forces exactly six blocks in the order `A U V D Uinv Vinv` and one certificate. Zero dimensions are admitted (`0 × n`, `m × 0`).
Integers must match `0` or `-?[1-9][0-9]*` (arbitrary size). Rejected with a message: `+2`, `-0`, leading zeros, tabs, CRLF, non-breaking space, Unicode minus, decimals, blank lines, unknown lines,
duplicate or missing matrices, header/row mismatches, wrong shapes.
*Deliberately stricter than the Lean parser:* `SNFCert/Cert/TestEdge.lean` records that the Lean command accepts tabs, CRLF, `-0` and leading zeros; the audit reader rejects those four,
so a production file using them would be reported as an error, never skipped. No production file does.

**Sparse rows.** `SparseMat.toMat` (`SNFCert/Sparse/Defs.lean`) defines entry `(i,j)` as the **sum** of the values stored at column `j` of row `i`. The audit uses that meaning
(repeated columns are added; `(0,3),(0,-1)` is the entry 2; `(0,1),(0,-1)` is 0) and, as a separate required check, the canonical form that `SparseCertificate.checkShape` demands:
columns strictly increasing, values nonzero, columns `< n`, exactly `m` rows. A column index `≥ n` is an error (Lean's `toMat` would silently ignore it). A repeated or unsorted column
makes the identities hold or fail on the summed matrix **and** makes the canonical-form check fail, with the position in the message.

## 5. What is checked

Required (failure ⇒ FAIL):

| check | dense | sparse |
|---|---|---|
| shapes, `mA`/`nA`, `len d = min(m,n)`, indices in range | yes | yes |
| canonical form of rows | — | yes |
| `U·A = T` | — | yes |
| `T·V = diag(d)` | — | yes |
| `U·A·V = D` / `= diag(d)` computed from `U, A, V` alone | `U·A·V = D` and `D` diagonal | yes (independent of `T`) |
| `U·Uinv = I`, `V·Vinv = I` (the obligations of `Certificate.check`) | yes | yes |
| `Uinv·U = I`, `Vinv·V = I` (implied for square integer matrices; kept as a sanity check) | yes | yes |
| if `Uinv`/`Vinv` are absent: exact inverse over ℚ, which must be integral (unimodularity) | yes (2 certificates) | — |

Reported separately (the **Smith extras**; they decide the verdict only for files read by `#snf_cert … strict`, found by scanning the Lean sources):
all diagonal entries `≥ 0`; divisibility chain `d₀ ∣ d₁ ∣ …` with the diagonal padded by zeros to `n` entries (so zeros must come last). A certificate that passes the required
checks but not these is a valid *diagonalization* (Theorem 1 of the project applies) and is reported as such, with the exact reason. Arithmetic is Python `int`/`Fraction` only; there is no floating point
(a test greps the source for it).

## 6. Results

Discovery (the repository is walked; `.git`, `.lake`, `.claude` and the audit's own output directory are skipped). Full listing: [`audit_full.txt`](repair_certificate_audit_data/audit_full.txt).

| category | files |
|---|---|
| Lean data modules (`namespace SNFCert.Data.*`): `SNFCert/Data` (3 dense, 11 sparse) + `SNFCert/Lib/Data` (1 dense) | **15**, all read |
| text certificates, production inputs: `certs/*.txt` (10), `certs/dp/*.txt` (9), `data/crossmore/*.cert` (2) | **21**, all read |
| text certificates in fixtures and experiments (`SNFCert/Cert/testdata`, `tests/golden`, `experiments`, `docs/reports` evidence) | 67 files, run only as an informational survey |
| Lean files with other matrix literals, **excluded** | 8 (see below) |
| text files without matrix headers (not certificates) | 74 |
| uncategorised (would need a decision; the audit fails if any appears) | **0** |

Exclusions and why: `SNFCert/Roadmap/PsiS3Data.lean` (matrices `Q R P1 P2 M N` of the Ψ-S₃ isomorphism, not an SNF certificate; their four equations are checked by the kernel in `PsiS3.lean`);
`experiments/hexprobe/HexProbe/Data/*.lean` ×7 (one matrix `rows` per group for a probe of the `hex` library, no certificate). The 74 files without matrix headers are
`data/modcert/` (32, modular certificates of another kind), `certs/oracle/` (5, symbol lists), `docs/reports/**` data and logs, `experiments/hexprobe/logs/`, one script table, one empty fixture.

**Certificates checked: 38 instances (15 Lean modules + 21 text files; `snf_certificates.txt` holds two blocks) = 11 lean-sparse + 5 lean-dense + 22 text-v0; PASS 38, FAIL 0, ERROR 0.**
Slowest instance: `BCModelA5` (2939×209, 5902 nonzeros in `A`), 0.33 s; the whole run takes about 1.5 s.

**Counting each certificate once.** Instances are identified by a SHA-256 of `(m, n, A, U, V, diag D)` (the inverses are determined by `U`, `V`). The 38 instances are **24 distinct certificates**;
14 instances are repeats of the same certificate in another format (the sparse files were exported from the dense Lean files or the text files, and the audit confirms they agree entry by entry):

| # | certificate | shape m×n | free rank | torsion (d>1) | sources (instances) | read by `strict` |
|---|---|---|---|---|---|---|
| 1 | BCModelS3 | 26×11 | 0 | 2 | `SNFCert/Data/BCModelS3.lean`<br>`certs/bc_model_s3_n2.txt` | no |
| 2 | C2xS3 | 59×42 | 0 | 2^5 × 4 | `SNFCert/Data/C2S3.lean`<br>`SNFCert/Data/Sparse/C2xS3.lean`<br>`certs/c2s3_certificate.txt` | no |
| 3 | S3 | 10×7 | 0 | 2 | `SNFCert/Data/Snf.lean` (S3)<br>`SNFCert/Data/Sparse/S3.lean`<br>`certs/snf_certificates.txt` (S_3) | no |
| 4 | S4 | 54×32 | 0 | 2^3 | `SNFCert/Data/Snf.lean` (S4)<br>`SNFCert/Data/Sparse/S4.lean`<br>`certs/snf_certificates.txt` (S_4) | no |
| 5 | A5 | 45×26 | 0 | 2^3 | `SNFCert/Data/Sparse/A5.lean`<br>`certs/a5_n2.txt` | no |
| 6 | BCModelA5 | 2939×209 | 0 | 2^3 | `SNFCert/Data/Sparse/BCModelA5.lean` | no |
| 7 | BCModelC2xS3 | 163×68 | 0 | 2^5 × 4 | `SNFCert/Data/Sparse/BCModelC2xS3.lean`<br>`certs/bc_model_c2xs3_n2.txt` | no |
| 8 | BCModelS4 | 542×107 | 0 | 2^3 | `SNFCert/Data/Sparse/BCModelS4.lean`<br>`certs/bc_model_s4_n2.txt` | no |
| 9 | D5 | 26×16 | 0 | 2^2 | `SNFCert/Data/Sparse/D5.lean`<br>`certs/d5_n2.txt` | no |
| 10 | D7 | 50×29 | 0 | 2^2 × 4 | `SNFCert/Data/Sparse/D7.lean`<br>`certs/d7_n2.txt` | no |
| 11 | S5 | 142×68 | 0 | 2^6 × 4 | `SNFCert/Data/Sparse/S5.lean`<br>`certs/s5_n2.txt` | no |
| 12 | S6 | 591×259 | 0 | 2^31 × 4^3 × 8 | `SNFCert/Data/Sparse/S6.lean`<br>`certs/s6_n2.txt` | no |
| 13 | BCModelC3 | 4×5 | 1 | 0 | `SNFCert/Lib/Data/BCModelC3.lean` | no |
| 14 | Q11 | 30×30 | 1 | 2^4 × 10 | `certs/dp/dp11_interior.txt` | yes |
| 15 | Q13 | 42×42 | 2 | 2^5 × 14 | `certs/dp/dp13_interior.txt` | yes |
| 16 | Q17 | 72×72 | 5 | 2^7 × 24 | `certs/dp/dp17_interior.txt` | yes |
| 17 | Q19 | 90×90 | 7 | 2^8 × 30 | `certs/dp/dp19_interior.txt` | yes |
| 18 | Q23 | 132×132 | 12 | 2^10 × 44 | `certs/dp/dp23_interior.txt` | yes |
| 19 | Q29 | 210×210 | 22 | 2^13 × 70 | `certs/dp/dp29_interior.txt` | yes |
| 20 | Q31 | 240×240 | 26 | 2^14 × 80 | `certs/dp/dp31_interior.txt` | yes |
| 21 | Q5 | 6×6 | 0 | 2^2 | `certs/dp/dp5_interior.txt` | yes |
| 22 | Q7 | 12×12 | 0 | 2^2 × 4 | `certs/dp/dp7_interior.txt` | yes |
| 23 | D5 | 74×24 | 0 | 2^2 | `data/crossmore/D5.cert` | no |
| 24 | D7 | 146×41 | 0 | 2^2 × 4 | `data/crossmore/D7.cert` | no |

Notes on the table. (a) Every instance satisfies **both** Smith extras (all diagonal entries `≥ 0`, divisibility chain), so every certificate is a Smith-normalised diagonalization, not only a diagonalization.
(b) The 9 `strict` certificates are exactly the 9 `Q_p` files of `SNFCert/DpCerts/Certs.lean` (`#snf_cert "certs/dp/dp<p>_interior.txt" strict`), found by scanning the Lean sources; for them the Smith extras are required and hold.
(c) Two certificates have no `Uinv`/`Vinv` in their text source (`certs/snf_certificates.txt`, blocks `S_3` and `S_4`); the audit computed the exact inverses itself and found them integral
(the Lean data files carry the exporter's inverses; the shared digest does not include them, but they are determined by `U` and `V`, and the Lean copies were checked against `U`, `V` on their own: `U·Uinv = I` holds in `Data/Snf.lean`).
(d) `BCModelC3` (4×5, free rank 1) has no text or sparse counterpart in `certs/`.
(e) The torsion column reads `2^5 × 4` as `(ℤ/2)⁵ × ℤ/4`. These are the cokernels of the **matrices**; whether a matrix presents `BC_n(G)` is not part of this audit.

### Mutation testing

For each of the 38 instances the audit applies single-entry mutations to the in-memory copy (never to a file): for each of `A, U, V, Uinv, Vinv` and `D` (dense) or `T` and `d` (sparse), `+1` on the first nonzero entry and `1`
at the first zero entry. **459 mutations; 459 rejected; 0 survived.** Rejection reason of the first failing required check: `U·A·V = D` 216, `U·Uinv = I` 72, `V·Vinv = I` 72, `U·A = T` 66, `T·V = diag(d)` 33
(mutations stop at the first failure, so these count first causes, not all causes). Detail per certificate: end of [`audit_full.txt`](repair_certificate_audit_data/audit_full.txt).

### Fixtures and experiments (informational, not counted above)

With `--fixtures` the reader is also run over the 67 fixture files (`SNFCert/Cert/testdata`, `tests/golden`, `experiments`, one `docs/reports` evidence file): 69 certificate instances, 33 PASS, 15 FAIL, 21 ERROR.
These files exist to be rejected or to exercise parsers, so a rejection is the expected outcome for many of them (for example `s3_badA.txt` fails `U·A·V = D`, `s3_nonunimodular.txt` fails the unimodularity check, `s3_dup.txt`
is an error: duplicate matrix). Some ERRORs come from the reader being stricter than Lean: `TestEdge.lean` records that the Lean command accepts tabs, CRLF, `-0` and leading zeros (the reader rejects them) and rejects `+2`, Unicode minus and
no-break space (so does the reader). Files read under `strict` in the Lean tests (`target_diag23.txt`, `target_diag_neg.txt`) are reported FAIL because their Smith extras fail, which is what those Lean tests expect. This survey makes no claim about the fixtures beyond what the reader says.

### The same audit on `master`

`--root` points the audit at another checkout. On the worktree of `master` (`5ee6673`, 82 commits ahead): 15 + 21 files, 38 instances, the same 24 distinct certificates (the set of
`(file, label, digest)` triples is identical to the one of this checkout, checked), 459/459 mutations rejected ([`audit_other_root.txt`](repair_certificate_audit_data/audit_other_root.txt)).

## 7. Tests of the auditor

`python3 -I scripts/test_audit_reparse.py -v` ([`unit_tests.txt`](repair_certificate_audit_data/unit_tests.txt)): **42 tests, OK, about 0.3 s.** They cover:

* integers: `Int.negSucc 0 = -1`, `Int.negSucc 4 = -5`, `Int.ofNat`, plain and negative numerals, parentheses, 10³⁰, and 12 malformed forms (`Int.negSucc -1`, `Int.neg 3`, `+3`, `1.5`, `[1,]`, …), each with a position;
* malformed Lean modules: theorem inside, `def` outside a namespace, unclosed or mismatching namespace, wrong type, extra, missing or duplicate definition, wrong namespace, `mA`/`nA` mismatch, stray character, unterminated comment;
* wrong dimensions (ragged `A`, `U`/`V`/`D` of the wrong size) and wrong indices (sparse column out of range, `d` of wrong length, too many or too few rows, `T` missing a row);
* sparse semantics: repeated columns are summed (identities hold) **and** flagged by the canonical-form check; repeated columns that cancel; unsorted rows flagged, not dropped; a wrong `T` or `d`; a lying `T` cannot hide a wrong product because `U·A·V = diag(d)` is also computed from `U, A, V` alone;
* diagonalization versus Smith: `diag(2,3)` passes the required checks and fails the chain; a negative diagonal entry fails the signs; zeros must come last; a non-diagonal `D` is FAIL;
* text format: negative entries, absent inverses computed, non-unimodular `U` is FAIL, a wrong inverse is FAIL, 20 malformed inputs all raise, the error names the line, `CERT 1`, empty dimensions, 10⁴⁰;
* real data: regression on `Int.negSucc 0` in `SNFCert/Data/Snf.lean`; one certificate (S₃) read from three formats has one digest; every single-matrix alteration of four real certificates is rejected; mutation does not alter the original; the `strict` list comes from the Lean sources;
* discovery bookkeeping on a temporary tree (every candidate lands in exactly one category; an unknown certificate-like file is *uncategorised*) and the exit codes of the command line;
* independence: the module imports none of the producers and no numeric library, and uses no floating point.

Do the tests have teeth? [`auditor_mutants.txt`](repair_certificate_audit_data/auditor_mutants.txt): the tests were run against four deliberately broken **copies** of the auditor. M1 (`negSucc n` read as `-n`, the original bug) is caught (7 failures);
M2 (repeated columns overwrite instead of adding) is caught (2); M3 (the check `T·V = diag(d)` skipped) is caught (1); **M4 (the left-inverse checks skipped) is not caught**, by design: for square integer matrices `U·Uinv = I` implies `Uinv·U = I`,
so that check is a redundant sanity check that no input can distinguish.

## 8. Change to `paper/writeup.tex`

Only the reproducibility material of the "independent checks" subsection was edited: the closing sentence that said the scripts and outputs were not saved, the paragraph "A reproducibility defect" and its `\todo`.
The itemised list of what was run in the read-only review of 2 Dec is left as it was (it describes that session); the new paragraph states what is now archived and what it does and does not establish. The local, uncommitted `writeup.tex` of this checkout was the file edited.
The PDF was not rendered (no LaTeX run); `python3 -I scripts/check_tex_syntax.py paper/writeup.tex` (syntax sanity: OK) and `python3 -I scripts/check_tex_names.py paper/writeup.tex` (70 cited names, 0 unresolved) were run on the result. A diff against the copy taken before the edit shows changes only in the lines described here; the file keeps its other 4 `\todo` markers.

## 9. How to reproduce

From the repository root; Python 3 only.

```bash
python3 -I scripts/test_audit_reparse.py -v                                  # 42 tests
python3 -I scripts/audit_reparse.py                                          # discovery + audit of all production certificates
python3 -I scripts/audit_reparse.py --mutate --fixtures --json out.json      # + mutations + fixture survey + machine-readable results
python3 -I scripts/audit_reparse.py --files certs/s6_n2.txt SNFCert/Data/Sparse/S6.lean   # a chosen set, strict
python3 -I scripts/audit_reparse.py --root /path/to/another/checkout --mutate
bash docs/reports/repair_certificate_audit_data/reproduce.sh                 # regenerates every file of the data directory
```
Exit status 0 means: every audited certificate passes, there is no reader error, nothing is uncategorised, and (with `--mutate`) every mutation is rejected.
To compare with the saved evidence, ignore the timings: `diff <(grep -v seconds audit_full.json) <(grep -v seconds out.json)` (the environment block differs by date and machine).

Files in [`repair_certificate_audit_data/`](repair_certificate_audit_data/): `reproduce.sh`; `before_unchanged_scripts.txt` (the failure of the old scripts, with their hashes); `unit_tests.txt`;
`audit_full.txt` and `audit_full.json` (full run with mutations and fixtures survey); `legacy_ctor_wrapper.txt` (the old `NAME=file` command line, now forwarded); `audit_other_root.txt` (second checkout);
`auditor_mutants.txt`; `environment.txt`; `inputs.sha256` (SHA-256 of the 103 files read: 36 production, 67 fixtures).

## 10. Limitations and what is still pending

* **This is not a proof and not a Lean check.** It is a second implementation of the same identities, in Python, sharing no code with the exporters or with Lean. It is evidence for the 24 certificates; the kernel check remains the authority.
* **It says nothing about the groups.** The audit checks that `U·A·V = D` with unimodular `U, V`; that `A` is the relation matrix of `BC_n(G)` (or the Theorem 5.2 matrix) is the separate, unproved link described in `docs/STATUS.md` §4.
  The matrices of `S₅` and `S₆` in particular are certificates of Julia's matrices only.
* **Independence is partial.** The reader and the arithmetic are independent of Lean's elaborator and of the producers, but the audit takes the Lean *text* of the data files as given; it does not check that the Lean theorems quote those files (that is `scripts/check_data_deps.py` and the kernel).
  It shares the author's reading of the format with `docs/spec/formats.md`; a misreading common to both would not be seen.
* **Stricter than Lean on four text-format leniencies** (tabs, CRLF, `-0`, leading zeros): they are errors here. No production file uses them.
* **Fixtures are not audited**, only surveyed; `data/modcert/` (modular certificates), `SNFCert/Modular/Data/*.lean` and the `BC/Stage*` relation literals are other kinds of data and are out of scope; the `PsiS3Data.lean` matrices are checked by the kernel only.
* **Not wired into `scripts/ci.sh`.** Adding `python3 -I scripts/test_audit_reparse.py` and `python3 -I scripts/audit_reparse.py` as gates is a small change (about 2 s together); it was not made because it edits the shared gate script and this checkout is 82 commits behind `master`.
* **Single run on one machine** (macOS, Python 3.14.7); no cross-platform or cross-version run. Timings are single measurements.
* **Not done:** no Julia re-execution, no full Lean rebuild, no PDF rendering, no push. `paper/writeup.tex` (whose local, uncommitted version holds the reproducibility paragraph described in section 8) is not part of the commit. `scripts/audit_reparse_ctor.py` and the references to it in `docs/reports/C10_audit_merged.md` and the guides were left as historical text.
