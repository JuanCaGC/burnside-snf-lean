# C5 — independent audit of the Lean development (red team)

Branch `claude/fervent-lamport-g604j9`. Auditor: a Claude session that did **not** write the audited code
(AI-assisted audit: the student must re-run the commands below and be able to explain each finding).
Scope: `SNFCert/{Core,Torsion,Checker,Instances,InstancesC2S3,Axioms}.lean`, `SNFCert/Data/*.lean`,
`scripts/export_snf.py`, `NOTES.md`, `CLAUDE.md`, docstrings. `Toy.lean`/`Spike/` only for the build status.
No theorem statement was changed. Edits outside the new files: one docstring typo (`Instances.lean`, finding L1)
and the root import line.

## 0. Verdict in one paragraph

I found **no soundness bug**: the theorems say what they claim, `Certificate.check` is exactly the conjunction
it advertises, the axiom base is `propext, Classical.choice, Quot.sound`, and the new mutation tests show that every
single kind of corruption is rejected by the conjunct one expects. The real weaknesses are all about **meaning,
not soundness**: (i) nothing in Lean ties `Data.*.A` to `BC_n(G)` (known, F1); (ii) the S₃/S₄ data cannot be
re-derived from anything in the repository because the source file `snf_certificates.txt` lives outside it (F2);
(iii) the shape literals `10 7`, `54 32`, `59 42` are repeated by hand and the `*_wf` theorems are not connected to
the `*_group` theorems (F3); (iv) several sentences in `NOTES.md`/docstrings are stale (§7).

## Commands used (all run from the repository root, `export PATH="$HOME/.elan/bin:$PATH"`)

```bash
bash scripts/cloud_bootstrap.sh                     # step 0: OK (no network problem), Lean 4.35.0
lake build                                          # whole project (see §6 for the OOM incident and timings)
python3 -I scripts/audit_reparse.py C2xS3=certs/c2s3_certificate.txt     # check 4 (new script)
python3 -I scripts/export_snf.py certs/c2s3_certificate.txt $TMP/C2S3_regen.lean && diff $TMP/C2S3_regen.lean SNFCert/Data/C2S3.lean
grep -rnE '\b(native_decide|sorry|axiom|unsafe|implemented_by|partial|opaque)\b|@\[extern|@\[(csimp|export)|ofReduceBool|macro|elab |syntax |run_cmd|initialize' SNFCert.lean SNFCert --include=*.lean --exclude-dir=Spike --exclude=Toy.lean
python3 scripts/timeit.py 1200 SNFCert/Instances.lean        # timings, one Lean process at a time
lake build SNFCert.NegativeTests                              # the new permanent tests
```

---

## 1. Statement faithfulness — **OK** (with remarks)

Notation: `A ∈ ℤ^{m×n}`, `rowSpan A = {x·A : x ∈ ℤ^m} ⊆ ℤ^n`, `Coker A = ℤ^n / rowSpan A`.

| Lean | Plain mathematics | Verdict |
|---|---|---|
| `rowSpan A = LinearMap.range A.vecMulLinear` (`Core.lean:26`) | ℤ-span of the **rows** (`vecMulLinear x = x ᵥ* A`) | OK; checked semantically in `NegativeTests` (orientation section: `(2,3)∈rowSpan [[2,3]]`, `(1,0)∉`, `(1)∈rowSpan [[2],[3]]`) |
| `Coker A` (`Core.lean:30`) | the group with `n` generators and one relation per row | OK. No transposition anywhere in Lean; the Julia side is `coker(Aᵀ)` in OSCAR convention but the exported file lists relation rows (`gen_cert.jl`: `rows`, `ncols`), consistent |
| `IsDiagRect D := ∀ i j, i = j ∨ D i j = 0` (`Core.lean:35`) | all entries off the main diagonal vanish; for `m > n` rows `≥ n` are zero, for `m < n` columns `≥ m` are zero | OK. Nothing is required of the diagonal entries |
| `diagEntry D j = if j < m then D j j else 0` (`Core.lean:44`) | `d_j`, padded by `0` for `j ≥ m` | OK: a generator with no row is free, `0` is right |
| Theorem 1 `Coker A ≃+ Π j, ZMod |d_j|` (`Core.lean:142,157`) | `ℤ^n/rowspan A ≅ ⊕ ℤ/|d_j|`, `ZMod 0 = ℤ` | OK. Hypotheses `IsUnit U.det`, `IsUnit V.det`, `U*A*V = D`, `IsDiagRect D` are the standard ones. Additive iso (group iso), not ring iso, which is what is meant |
| `freeRank d`, `torsionInvariants d` (`Core.lean:48,51`) | `#{j : d_j = 0}`; the list of `|d_j| > 1` in index order | OK: `|d|=1` dropped (`ℤ/1 = 0`), sign removed by `natAbs`, `0` excluded from torsion (`0 > 1` false) |
| Theorem 2 (`Torsion.lean:145,154`) | `Coker A ≅ ℤ^{freeRank} × Π_{|d_j|>1} ℤ/|d_j|` | OK. **Remark**: `torsionInvariants` are the *invariant factors* only if `D` satisfies the divisibility chain; without it they are just a list of orders (e.g. `diag(2,3)` gives `[2,3]`, not `[6]`; tested in `NegativeTests`, `cNoChain`). The statement is still a true iso |
| `Certificate.check` (`Checker.lean:57`) | `UAV=D ∧ U·Uinv=1 ∧ V·Vinv=1 ∧ IsDiagRect D` | OK (`NegativeTests.check_eq_true_iff` proves exactly this iff). Right inverses suffice over a commutative ring (`Matrix.isUnit_det_of_right_inverse`) |
| `Certificate.sound` (`Checker.lean:91`) | `check = true → Nonempty (Coker A ≃+ …)` | OK |
| `S3_group`, `S4_group`, `C2S3_group` | `Coker (toMat m n Data.X.A) ≃+ ZMod 2 / (Fin 3 → ZMod 2) / (Fin 5 → ZMod 2) × ZMod 4` | OK as statements **about the matrix `toMat m n Data.X.A`**; see F1–F3 for what that matrix is |

Small points: `Nonempty (… ≃+ …)` states "isomorphic", not a canonical iso. `checkSmith`'s docstring says "Smith form"
but only tests the chain (signs are not tested; `|d|` is used everywhere, so irrelevant to soundness).

## 2. Vacuity — **OK**

The hypotheses are satisfiable well beyond the three big instances. `NegativeTests.lean` §5 builds certificates,
proves `check = true` by `decide +kernel` and reads the invariants for: `m=n=0`; `m=0<n=2` (`ℤ²`, tests the padding of
`diagEntry`); `n=0<m=2`; `m=1<n=3` (`ℤ²×ℤ/2`, and the general `Certificate.sound` is instantiated there); `m=2>n=1`
(`ℤ/2`); the zero matrix (`ℤ²`); negative entry `[-3]` (`ℤ/3`) and `[-1]` (trivial); and the two orientation
cases `[[2,3]]` (free rank 1) versus `[[2],[3]]` (trivial group). All as expected, so the theorems are not vacuous
and `m ≠ n` is handled.

## 3. Glue (`toMat`, `WF`) — **issue (low), mitigated**

* `toMat m n L i j = (L.getD i []).getD j 0` (`Checker.lean:22`): out-of-range entries are silently `0`, extra
  rows/columns are silently dropped. Demonstrated by `examples` in `NegativeTests` §4 (ragged row, extra row, missing row);
  in each case `WF` is `false`.
* The `*_wf` theorems (`Instances.lean:23,27`, `InstancesC2S3.lean:26`) do prove, by `decide +kernel`, `WF` for **all six**
  matrices `A,U,V,D,Uinv,Vinv` with the right shapes (`10 7/10 10/7 7/10 7/10 10/7 7`, `54 32/…`, `59 42/…`). OK.
* **F3 (low)**: `toMat_apply` and `WF.getElem` are not used by any other theorem, and `S3_wf` is a separate theorem
  from `S3_group`; the numbers `10 7` are typed independently in both. If someone edited the data and one literal,
  `lake build` would still catch it (the other theorem fails), but nothing in the statement of `S3_group` records
  well-formedness. The generated constants `Data.S3.mA`, `nA` are never used. Suggested fix (new theorem, not a
  change of `S3_group`): `theorem S3_group_wf : WF 10 7 Data.S3.A = true ∧ … ∧ Nonempty (…)` and define the shapes
  from `Data.S3.mA/nA`.
* The "entry spot-check" `example`s (`Instances.lean:32-96`, 64 of them; `InstancesC2S3.lean:31-62`) compare `Data` with
  literals that, by the comments, were copied from the text certificate. They are only as good as that copy; they cover
  8 entries of each of `A,U,V,D` (e.g. 8 of the 70 entries of S₃'s `A`, 8 of 1728 for S₄'s `A`) and never `Uinv/Vinv`. For C2×S3 the full independent comparison is
  now done by `scripts/audit_reparse.py` (§4). They are *not* a substitute for it.

## 4. Exporter — **OK for C2×S3; NOT CHECKED for S₃, S₄ (F2)**

* `scripts/audit_reparse.py` (new) parses `SNFCert/Data/*.lean` with a regex over the raw text and `certs/*.txt` with
  a different parser, without importing the exporter. Result on the current tree: for namespace `C2xS3`, all six
  matrices are **identical** to the blocks of `certs/c2s3_certificate.txt`, and the script confirms the transpose, the
  row-reversed and the column-reversed matrices are different from each one (so a transposition would have been seen).
  For `S3`, `S4`, `C2xS3` it also re-verifies, in exact integer arithmetic: shapes, `mA/nA`, `UAV=D`, `U·Uinv=Uinv·U=I`,
  `V·Vinv=Vinv·V=I`, `D` diagonal, free rank 0 and torsion `[2]`, `[2,2,2]`, `[2,2,2,2,2,4]`, divisibility chain.
* Re-running the exporter on `certs/c2s3_certificate.txt` regenerates `Data/C2S3.lean` **byte-identically**.
* Exporter negative tests (scratch copies of the certificate): dropping a row of `A` (header unchanged) → exit 1; changing
  one entry of `A` → `AssertionError: U A V != D`; swapping two rows of `U` → same; transposing `D` with updated header →
  shape assertion. Removing the `Uinv` block is accepted and the inverse recomputed by Fractions (documented behaviour; Lean re-checks it).
  No silent drop/reorder/transpose found.
* The exporter is irrelevant for soundness of "Coker(X) ≅ …" for the `X` that ends up in Lean, but a consistent
  corruption of `A, U, D` (all three) would pass both exporter and Lean and only change *which matrix* is certified.
  Only an independent source for `A` (Julia run, or the Lean definition of task C2) detects that.
* **F2 (medium)**: `Data/Snf.lean` (S₃, S₄) is "generated from `snf_certificates.txt`", a file in `~/Groups/bc/` that is **not in
  the repository** (`find / -name 'snf_certificates*'` finds nothing; `certs/` has only the newer files). So the S₃/S₄ data
  cannot be regenerated or re-compared here. What I could verify: the data is internally consistent (above) and
  **identical** in all three commits that contain it (`d206737:SNFCert/Spike/Data.lean`, `dd82b92`, `80ad49e`),
  supporting the NOTES claim "regenerated; content unchanged". Fix: copy `snf_certificates.txt` into `certs/` (or regenerate S₃, S₄
  with `scripts/gen_cert.jl`) and run `audit_reparse.py S3=… S4=…`. The generated header comment only records the basename.

## 5. Mutation tests — **done** (`SNFCert/NegativeTests.lean`, imported by `SNFCert.lean`)

For the real S₃ certificate (10×7), one entry of each of `A, U, V, D, Uinv, Vinv` is changed by `bump` (list level, shape
preserved and re-proved with `WF`); `check = false` is proved by `decide +kernel` for each, and for each the failing conjunct
is proved false while the others are inherited from `S3_UAV`, `S3_UUinv`, `S3_VVinv`, `S3_diag` (table in the file header).
Extra: (a) `D` corrupted on the diagonal (`ℤ/2 → ℤ/3`), rejected via `U A V = D`; (b) `D` corrupted off the diagonal; (c) a certificate
where **only** `IsDiagRect` fails (`D' = D + e₀₁`, `A' = Uinv·D'·Vinv`, real `U,V,Uinv,Vinv`); (d) a forged "unimodular"
`U=[2]` — proved that **no** `Uinv` exists, so no forged certificate with that `U` is accepted.
Meta-check that the tests have teeth: I compiled a scratch file with the opposite claims (`S3cert.check = false`,
`mutA.check = true`, `setEntry … (-2) = Data.S3.A`, …); all fail with "`decide` proved that the proposition … is false".
Axioms of every `*_rejected` theorem: `propext, Classical.choice, Quot.sound`.
**Not tested**: corrupting S₄ or C₂×S₃ (only S₃ was asked for; they use the same `check`), and corruptions that cancel out
(e.g. changing `A` and `D` consistently), which are by design accepted.

## 6. Trust base — **OK**

`#print axioms` (from the build log, `SNFCert/Axioms.lean`): `coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`,
`Certificate.sound`, `S3_group`, `S4_group`, `C2S3_group` each depend on exactly `[propext, Classical.choice, Quot.sound]`.
The same holds for the new `*_rejected` theorems.

`grep` (command above, excluding `Spike/` and `Toy.lean`): the only hits are the word `native_decide` inside the docstring
`Instances.lean:116` ("no `native_decide`") and `set_option maxHeartbeats 0` in the two generated data files. No `sorry`,
`axiom`, `unsafe`, `implemented_by`, `@[extern]`, `partial`, `opaque`, macros or `run_cmd` in `SNFCert/` reachable from
the root. (`SNFCert/Spike/Experiments/TestListsS4native.lean` uses `native_decide`, but it is not imported by the root
and not built by `lake build`.) `lake build` prints no `sorry` warning.

**What `decide +kernel` trusts.** `decide p` needs an instance `Decidable p`; `decide +kernel` skips the elaborator's
reduction and asks the **kernel** to evaluate `Decidable.decide p` to `true` by definitional unfolding, producing
the proof term `of_decide_eq_true (Eq.refl true)`. The only things trusted are the Lean kernel (its type checker, including
its built-in fast `Nat` arithmetic) and the definitions in the statement. No axiom is added, which is why `#print axioms`
shows only the three standard ones. Plain `decide` is the same proof term but evaluated by the (slower) elaborator
first, hence the `maxRecDepth`/heartbeat failures noted in `NOTES.md`; the kernel re-checks it anyway. `native_decide`
instead compiles the instance to machine code and runs it, adding the axiom `Lean.ofReduceBool`: it trusts the compiler, the
interpreter/evaluator, and any `@[implemented_by]`/`@[extern]` in the dependencies. This project does not use it.
`Classical.choice` appears because Mathlib's `Submodule`, `Matrix.det`, `Quotient`/`ZMod` machinery uses it.

**Complete list of what the reader must trust for "`Coker (toMat 10 7 Data.S3.A) ≃+ ZMod 2`":**
the Lean kernel; the definitions of Mathlib that occur in the statement (`Matrix`, `Matrix.vecMul`, `LinearMap.range`,
`Submodule` quotient, `ZMod`, `AddEquiv`); the project definitions `rowSpan, Coker, toMat` and the literal list `Data.S3.A`;
nothing else (not `Certificate`, `check`, `IsDiagRect`, `diagEntry`, `freeRank`, `torsionInvariants`, the exporter or Julia, because
those only occur in the proof). For the *interpretation* "this is `BC₂(S₃)`" see §8.

**Timings and an incident.** On this cloud machine (4 cores, 16 GB) a lone `lake build` takes **4 min 04 s**
(`SNFCert.Instances` 213 s, `Axioms` 8 s), not "≈ 2 min". `Instances.lean` needs ≈ 7–10 GB of RAM:
two `lake build`s at once were OOM-killed (`Lean exited with code 137`, `dmesg`: memory cgroup). That was my own mistake,
not a code problem, but it matters for CI sizing. Standalone `python3 scripts/timeit.py 1200 <file>` (one Lean process): `Instances.lean` **173 s**,
`InstancesC2S3.lean` **273 s**, `Toy.lean` 22 s (it still compiles, so D3 is only about what `lake build` covers),
`NegativeTests.lean` ≈ 17 s on top of `Instances`. Inside `lake build`: `Instances` 168–213 s, `NegativeTests` 16 s.
So the NOTES/CLAUDE.md figures (S₄ ≈ 34 s, C₂×S₃ ≈ 57 s for the whole file, `Instances` ≈ 105 s) are optimistic by
roughly 2–5× on this machine.

## 7. Docs vs reality — issues found (ranked)

| # | Where | Statement | Reality / fix |
|---|---|---|---|
| D1 | `NOTES.md` § "What is proved / checked so far", last bullet | "NOT yet proved: … `check` implies the matrix statements (soundness) …" | Stale: proved in Phase 1 (`Certificate.sound`). Delete or mark as historical |
| D2 | `NOTES.md` "Timings … full `lake build` ≈ 2 min; `Instances.lean` ≈ 105 s", `CLAUDE.md` "≈ 2 min", "S₄ ≈ 34 s, C₂×S₃ ≈ 57 s" | measured here: 4 min / 213 s (§6). Machine-dependent; say which machine |
| D3 | `NOTES.md` "`lake build` OK, no `sorry` outside `Experiments/`" (Phase 0 section) | `lake build` only builds modules reachable from the root; `Toy.lean`, `Spike/` are never built by it, so this says nothing about them (I checked: `Toy.lean` does still compile, 22 s; `Spike/` not rebuilt) |
| D4 | `NOTES.md` Status: axioms printed "for Theorems 1-2, `Certificate.sound`, `S3_group`, `S4_group`" | also `C2S3_group` (true, `Axioms.lean:10`); incomplete, not wrong |
| D5 | `Instances.lean:158` | "`ℤ³²` / rowspan(A) for … `BC₂(S₃)` (10×7)" | typo: `ℤ⁷`. **Fixed** (comment only) |
| D6 | `Instances.lean:122,132` | docstrings of `S3_check`/`S4_check` say "measured much slower on C2xS3: 318 s vs 57 s" | copy-paste; belongs to `InstancesC2S3.lean` only |
| D7 | `Instances.lean:7`, `Data/Snf.lean:1` | data "generated from `~/Groups/bc/snf_certificates.txt`" | file not in repo (F2) |
| D8 | `Instances.lean:31`, `NOTES.md` | entries "read off `snf_certificates.txt` directly" | cannot be verified from the repo (F2) |
| D9 | `Checker.lean:66` `checkSmith` "D is in Smith form" | tests only the chain, not signs/ordering of zeros beyond what the chain forces |
| D10 | `README.md` | still the Lake template ("To set up your new GitHub repository…") | replace by a real README |
| D11 | `scripts/export_snf.py` header | "Phase 0 spike" | the script is now the production exporter |
| D12 | `NOTES.md` layout table | does not list `NegativeTests.lean` | added in a short section at the end |

Claims I **checked and found true**: "all Lean files are imported by the root except Toy/Spike" (Data via `Instances`); "64 entry
spot-checks" (32 + 32); `Axioms.lean` content; "S₃/S₄ data unchanged by the regeneration" (git history, §4); the incident accounts in
`NOTES.md` (the Julia-side assertion against the paper value is indeed the only thing that could catch a wrong group: Lean cannot).

## 8. What is NOT proved (for the write-up)

(a) **That `A` is the relation matrix of `BC_n(G)`** as in Theorem 5.2 of arXiv:2112.12801. Lean knows only a list of integers.
`NOTES.md` itself records two runs where the generator was wrong and a *different* group was certified correctly
(`BC₂(S₆)` instead of `BC₂(C₂×S₃)`); Lean cannot see this.
(b) **That Theorem 5.2's presentation agrees with the direct definition** (§4 of the paper). E.g. `Data.S3.A` has 7 columns while the
direct definition for `S₃`, `n=2` has 11 symbols (`certs/oracle/direct_symbols_S3_n2.txt`): different presentations of
(claimed) isomorphic groups. No Lean statement relates them; task C2 is meant to.
(c) Correctness of Julia/GAP/OSCAR: irrelevant for soundness of the cokernel statement, relevant for (a).
(d) The exporter and the provenance of `Data/*.lean` (S₃/S₄ source not in the repo, F2); C₂×S₃ data is verified against `certs/`.
(e) `toMat`: trusted glue; its shape guard (`WF`) is checked separately per instance and not part of the group theorems (F3).
(f) Also not proved: uniqueness of the invariant factors (no theorem says `[2,2,2]` is *the* canonical invariant of the group;
`S4_group` is a plain isomorphism statement, which is all that is needed).

## 9. Findings ranked by severity

| ID | Sev | Finding | Where | Suggested fix |
|---|---|---|---|---|
| F1 | medium (meaning) | no Lean link `A ↔ BC_n(G)` | whole project | task C2; at least keep §8 in the write-up |
| F2 | medium | S₃/S₄ source file not in repo, not independently re-comparable | `Data/Snf.lean`, `Instances.lean:7` | commit `snf_certificates.txt` under `certs/`, run `audit_reparse.py` |
| F3 | low | shape literals repeated by hand; `*_wf` not tied to `*_group`; `mA/nA`, `toMat_apply`, `WF.getElem` unused | `Instances*.lean`, `Checker.lean:30-42` | new combined theorem `*_group_wf`, use `Data.X.mA/nA` |
| F4 | low | spot-check examples cover few entries, never `Uinv/Vinv` | `Instances.lean:32-96` | replace by `audit_reparse.py` in CI |
| F5 | low | `torsionInvariants` = invariant factors only with the chain; `check` does not enforce the chain | `Core.lean:51`, `Checker.lean:57` | document; use `checkSmith` for canonical forms |
| F6 | low (ops) | build ≈ 4 min and ≥ 7 GB RAM for `Instances.lean` | build | split `S4` into its own file (task C1) |
| D1–D12 | low | stale/over-claiming docs | §7 | edit |

*Not checked*: Julia/OSCAR code (not installed), the paper's mathematics, `Toy.lean`/`Spike/` beyond the compile status in §6.
