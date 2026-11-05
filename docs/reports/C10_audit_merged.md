# C10 — independent audit of the code merged on 2026-11-04/05 (R1, R4, R6, C9)

Branch `claude/amazing-archimedes-kncbfz` (written by Claude, AI-assisted; the student must be able to re-run every command below).
Audited tree: `8321a1f` ("Merge PR #10: R5") = `origin/master` at the start of the session; baseline "before the merges": `e261bba`
(`git log --oneline e261bba..HEAD | wc -l` → 102 commits). Machine: cloud container, 4 cores, 15 GB RAM, Lean 4.35.0, Mathlib `v4.35.0`.
Labels as in `tasks/R0_common.md`: **MEASURED** (a command I ran), **PROVED** (Lean build green), **COMPUTED** (a program says so),
**READ** (taken from a source), **JUDGEMENT** (my reading; the student should check it).
Raw outputs: `docs/reports/C10_data/`. New files of this task: this report, `SNFCert/NegativeTestsC10.lean` (+ 1 import line in `SNFCert.lean`),
`scripts/audit_reparse_ctor.py`, `docs/reports/C10_data/*`. **No existing statement, definition or proof was changed.**

## 0. Summary (10 lines)

1. **No soundness bug found** in R1, R4, R6 or C9. The merged tree builds green: `lake build` from an empty `.lake/build` → *Build completed successfully (9114 jobs)*, 350.5 s wall, 1126 s CPU, peak private memory 3.77 GB, 0 errors, 2241 warning lines (2104 of them "line exceeds 100 characters" in generated data), no `sorry` (§8).
2. **Statements unchanged (Q1).** Every Lean file that existed at `e261bba` is byte-identical (`git diff --quiet`) except `Instances, InstancesC2S3, SparseInstances, Data/{Snf,C2S3}, BC/StageGen, BC/Stage/S4` and the two aggregators `SNFCert.lean`, `Axioms.lean` (which only gained lines). In the former only proofs changed (`S*_check`, `S*_UAV…`), statements were added, or code was *moved verbatim* (`SparseInstances → SparseSmall`). The data of `Data/Snf.lean` and `Data/C2S3.lean` equals the pre-merge data (a Lean `decide +kernel` proof, axiom-free, not a Python comparison). The pre-merge `Instances.lean` text still compiles against the new data.
3. **The R1 bridge is sound and not vacuous (Q2).** `S3_check` now follows from (a) the sparse check, (b) the proved lemma `check_toCertificate`, (c) the proved lemma `toMat_toDense`, (d) the kernel-checked list equalities `S3_dense_eq` ("dense data = dense view of sparse data", exact lists of exact shape). It certifies the original dense matrices of `Data/Snf.lean`, `Data/C2S3.lean`. I added 31 negative tests (`NegativeTestsC10`) and ran 4 real data mutations; all are rejected.
4. **S4 stage split (Q3).** 246 = 246 theorems, statements *and* proofs identical after removing comments; 428 = 428 `def`s identical; `bash scripts/regen_stage.sh S4 2 split` gives an **empty `git diff`**. (Regenerating `C2xS3.lean` changes only 2 comment lines: the committed file was not regenerated after R1 changed the generator's docstring.)
5. **R4 (Q4) — one over-claim.** `Thm52Cross` says exactly what it claims (abstract isomorphism, via a common explicit group). `thm52_S3_psi_iso` has **the same Lean statement** as `thm52_S3_iso_BCModel`; the "induced by Ψ" content is only in the name/docstring/report: the kernel proves that a particular untrusted 11×7 matrix `Q` induces an isomorphism, not that `Q` *is* Ψ (for S₃, Ψ = id anyway). R4's own §4 "Honest limits (a)" says this; its §0 item 2, `NOTES.md` and the theorem name do not.
6. **R6 (Q5).** `actionEquiv` is the right *general* statement (a certified integer matrix identity `R·P = X·R` gives an automorphism of `Coker R`, `[v] ↦ [vP]`), but the Lean code never mentions `GL_r(𝔽_p)`, never says the generators generate it, never ties `R` to `B_n(𝔽_p^r)`; Norton's criterion is proved but **used nowhere**; only 2 of the report's 20 certificate files have a Lean instance in the default build (3 with the non-imported `P2R3N3L2`). The report states most of this (T1, T5, §4.5); two labels are too strong (§5).
7. **C9 (Q6).** `Declarative` / `mem_relB2` / `side_condition_iff` match the paper's (C), (V), (4.1), (4.2) as printed (I fetched the PDF: HTTP 200, 19 pages) and spec §1; no hidden hypotheses in `mem_relB2` (an unconditional `↔`). What they do **not** remove: the relations quantify over the *code-defined* list `T.symbols n` using *code-defined* helpers; non-symbol terms are dropped (`genVec = 0`); (V) is read for two *different* positions (the paper's wording is ambiguous). New: I proved `Nodup` of the symbol lists of S₃, S₄, C₂×S₃ by the kernel.
8. **Mutations (Q7).** 4 in-place data mutations of the real build (dense `Data.S3.A`, sparse `Data.Sparse.S3.A`, Modular `P3R2N2L3.R`, S₄ stage literal `reps`) → `lake build` fails in the expected module, then restored; 31 permanent negative tests in `NegativeTestsC10.lean` all pass (plus 3 `Nodup` checks).
9. **Axioms (Q8).** 77 `#print axioms` lines in the build log: 73 × `[propext, Classical.choice, Quot.sound]`, 4 × `[propext]` (the four already known), none with `sorryAx`/`ofReduceBool`. `grep` for `sorry|native_decide|axiom|unsafe|implemented_by|extern|partial` in `SNFCert/` (non-Spike): only a docstring.
10. **Small defects** (§9): C5's `audit_reparse.py` crashes on the new `--ctor` data (wrapper added); a tracked `.pyc` was modified; stale sentences in `NOTES.md`/`CLAUDE.md`; two over-labelled "PROVED" in R6; R1's 235 s/8 GB figures are cgroup-/warm-cache numbers (I measured 350 s from a cold container).

---

## 1. Q1 — Were statements changed? (answer: no)

### 1.1 Which files changed
```
git diff --name-status e261bba HEAD | grep -v '^A'
M  .gitignore  M NOTES.md  M SNFCert.lean  M SNFCert/Axioms.lean  M SNFCert/BC/Stage/S4.lean  M SNFCert/BC/StageGen.lean
M  SNFCert/Data/C2S3.lean  M SNFCert/Data/Snf.lean  M SNFCert/Instances.lean  M SNFCert/InstancesC2S3.lean  M SNFCert/SparseInstances.lean
M  scripts/__pycache__/audit_bc_py.cpython-313.pyc  M scripts/export_snf.py  M scripts/regen_stage.sh
```
All other pre-existing files — in particular `Core, Torsion, Checker, Sparse/Defs, Sparse/Soundness, BC/{Model,Group,Char}, Presentation` — are byte-identical:
```
git diff --quiet e261bba HEAD -- SNFCert/Core.lean SNFCert/Torsion.lean SNFCert/Checker.lean SNFCert/Sparse/Defs.lean \
  SNFCert/Sparse/Soundness.lean SNFCert/BC/Model.lean SNFCert/BC/Group.lean SNFCert/BC/Char.lean SNFCert/Presentation.lean && echo identical
→ identical
```
`certs/` is unchanged (`git diff --stat e261bba HEAD -- certs` is empty), `lakefile.toml`, `lean-toolchain` too.

### 1.2 File by file (I read the whole diff of each; MEASURED/READ)
| file | what changed | statements? |
|---|---|---|
| `SNFCert.lean` | 10 import lines added | – |
| `Axioms.lean` | imports + 15 `#print axioms` lines added | – |
| `Instances.lean` | import `SparseSmall`; new `S3_dense_eq`, `S4_dense_eq`; `S3_check`, `S4_check` re-proved (term from `Sparse.check_of_dense`); `S*_UAV, _UUinv, _VVinv, _diag` re-proved from `Certificate.check_parts S*_check`. **The types of `S3_check … S4_diag` are identical** (the diff shows the same `theorem NAME : TYPE` text on the removed and added side). `S3_group`, `S4_group`, `S3cert`, `S4cert`, `*_checkSmith`, spot-check `example`s: not in the diff. | none changed |
| `InstancesC2S3.lean` | same pattern for `C2S3_*` | none changed |
| `SparseInstances.lean` | the S₃, S₄, C₂×S₃ sections moved to `SparseSmall.lean`; `SparseMat.toDense` moved to `Sparse/Bridge.lean`. I diffed old vs new: `diff <(old sections) <(SparseSmall sections)` differs only by the two closing lines `end Sparse` / `end SNFCert`. Names and namespace (`SNFCert.Sparse`) unchanged. | none changed |
| `Data/Snf.lean`, `Data/C2S3.lean` | negative entries `-k` written `Int.negSucc (k-1)`; values must be unchanged → §1.3 | values equal |
| `BC/StageGen.lean`, `BC/Stage/S4.lean` | generator gets a `split` mode; `S4.lean` becomes the glue (`rows_eq`, `rows_length`), the rest is in `S4Parts/*` | §3 |

### 1.3 The data did not change (three independent checks)
1. **Regeneration.** `python3 scripts/export_snf.py --ctor certs/snf_certificates.txt X.lean` and `… certs/c2s3_certificate.txt Y.lean` are `cmp`-identical to the committed `Data/Snf.lean`, `Data/C2S3.lean`; without `--ctor` they are `cmp`-identical to the files at `e261bba` (so the exporter change is purely cosmetic).
2. **Lean proof, axiom-free** (`bash docs/reports/C10_data/make_olddata_check.sh OldData.lean`, 68 s): the file inlines the pre-merge `Data/Snf.lean` and `Data/C2S3.lean` under the namespace `OldData` and proves by `decide +kernel` that all `A U V D Uinv Vinv` of S3, S4, C2xS3 equal the current `SNFCert.Data.*`. Output: `'old_eq_new_S3' / '_S4' / '_C2S3' does not depend on any axioms`.
3. **The pre-merge `Instances.lean`, unmodified, compiles against the new data**: `git show e261bba:SNFCert/Instances.lean > OldInstances.lean; python3 scripts/memprof.py 900 lake env lean OldInstances.lean` → `rc=0 wall=142.1s peakAnon=5.11GB` (so the original dense proofs of `S3_check, S4_check, S3_group, S4_group` go through on the new data; this also re-measures R1's baseline: 142 s / 5.1 GB private vs the new `Instances.lean`: `rc=0 wall=19.2s peakAnon=1.20GB`; `InstancesC2S3.lean`: 21.2 s, 1.53 GB).
4. Independent Python parse (`python3 -I scripts/audit_reparse_ctor.py C2xS3=certs/c2s3_certificate.txt`, see §9 F3): `A U V D Uinv Vinv` of C₂×S₃ identical to `certs/c2s3_certificate.txt`; `A U V D` of S₃/S₄ identical to `certs/snf_certificates.txt` (a 6-line inline script; that file has no `Uinv/Vinv` blocks); `U·A·V = D`, `U·Uinv = I`, `V·Vinv = I` hold in exact Python integer arithmetic for all three.

### 1.4 The protected statements, textually and by `#check`
`coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`, `Certificate.check`, `Certificate.sound` live in `Core/Torsion/Checker.lean` (byte-identical, §1.1). `S3_group`, `S4_group`, `C2S3_group`: `git show e261bba:… | grep -n "theorem S3_group" -A3` and the same at `HEAD` print the same statement *and the same first proof lines* (only the line number moved: 159→183, 173→197, 95→108). `lake env lean docs/reports/C10_data/Statements_and_axioms.lean` prints, e.g.
```
S3_group : Nonempty (Coker (toMat 10 7 Data.S3.A) ≃+ ZMod 2)
S4_group : Nonempty (Coker (toMat 54 32 Data.S4.A) ≃+ (Fin 3 → ZMod 2))
C2S3_group : Nonempty (Coker (toMat 59 42 Data.C2xS3.A) ≃+ (Fin 5 → ZMod 2) × ZMod 4)
def Certificate.check := fun c => decide (c.U * c.A * c.V = c.D) && decide (c.U * c.Uinv = 1) && decide (c.V * c.Vinv = 1) && decide (IsDiagRect c.D)
```
and `#print axioms` of `S3_check, S4_check, C2S3_check, check_of_dense, S3_UAV, PsiS3.equiv, cokerEquivOfCert` = `[propext, Classical.choice, Quot.sound]`; of `S*_dense_eq` = `[propext]`.

**Conclusion Q1: no statement or definition changed meaning.**

## 2. Q2 — The R1 bridge in plain words

*Before.* `S3_check : S3cert.check = true` was four dense `decide +kernel` evaluations of Mathlib matrix products (115–177 s, 5–8 GB).
*Now.* The chain is:
1. `Data.Sparse.S3.*` (generated, untrusted) define a `SparseCertificate`; the kernel evaluates `S3_sparse_check : S3scert.check = true` (shape, `U·A = T`, `T·V = D`, `U·Uinv = I`, `V·Vinv = I` on sparse row lists; 0.4 s). Unchanged C1 code.
2. **Proved** (`SparseCertificate.check_toCertificate`, C1, byte-identical): a passing sparse check means the Mathlib matrices `SparseMat.toMat … c.A, c.U, …` satisfy the equations of `Certificate.check`.
3. **Proved** (`Bridge.toMat_toDense`, for *every* `X`, no hypothesis): `toMat m n (toDense m n X) = SparseMat.toMat m n X`, where `toDense m n X = [[(X.getD i []).val j | j<n] | i<m]` (exactly `m` rows of exactly `n` entries; `val` sums the values stored at column `j`).
4. **Kernel-checked** (`S3_dense_eq`): `toDense 10 7 Data.Sparse.S3.A = Data.S3.A ∧ … ∧ toDense 10 7 (diagS 10 d) = Data.S3.D ∧ …` — six exact equalities of concrete `List (List ℤ)` between the sparse data and the **original dense data** `Data.S3.*` of `Data/Snf.lean`.
5. **Proved** (`check_of_dense`): if the dense views of a passing sparse certificate are the lists `A U V D Ui Vi`, then the dense `Certificate` whose fields are `toMat` of those lists passes `Certificate.check`. By unfolding, that certificate *is* `S3cert` (its fields are `toMat 10 7 Data.S3.A`, …). Hence `S3_check`. The unchanged `Certificate.sound` then gives `S3_group`.

*Could `S*_dense_eq` be vacuous or weaker?* It is an equation between two concrete closed terms evaluated by the kernel; it is true iff the two lists are literally equal. It is **stronger** than what the old proof implicitly used: the old `toMat` silently pads/truncates (C5 glue concern), the new equality pins the exact shape of the dense lists. If the sparse and dense data disagreed in one entry the `decide` fails — shown by (i) the real mutation 1 of §7 (`Instances.lean:125` "Tactic `decide` proved that the proposition … is false") and (ii) 12 permanent tests (`S3_dense_*_falsifiable` ×6, `S3_sparse_*_falsifiable` ×2, S₄/C₂×S₃ for `A`, both directions) in `NegativeTestsC10.lean`. Note that `Data/Sparse/*.lean` was *generated from the dense data* (header "from Snf.lean") — circular only if one believed the dense data had been checked by the sparse check alone; here the loop is closed by the list equality, so no trust moves to the exporter.
*New proof dependencies.* The dense statements now depend on the sparse soundness theorems (`toMat_mulS`, …). Those are Lean theorems, so this adds no trust, only logical dependencies (`#print axioms S3_check` is standard).

**Conclusion Q2: sound; certifies the original dense matrices; not vacuous.**

## 3. Q3 — The S₄ stage split

* Counting (`grep -c '^theorem'`): old `Stage/S4.lean` 246; new glue 2 + `A1` 24 + `A2` 31 + `A3` 66 + `B` 109 + `C` 14 + `Lits` 0 = **246**.
* Python comparison (`python3 -I docs/reports/C10_data/compare_stage.py old_S4.lean SNFCert/BC/Stage/S4.lean SNFCert/BC/Stage/S4Parts/*.lean`; comments stripped, whitespace normalised; 674 declarations): same namespace `SNFCert.BC.Stage.S4` in every part, same set of 674 names, no duplicates, **all 246 theorems identical (statement and proof term) and all 428 defs identical**; the only textual differences were trailing `-- abelian subgroup k: order m` comments that moved to the next declaration at file boundaries.
* Regeneration: `bash scripts/regen_stage.sh S4 2 split` (36.7 s) → `git status --short`/`git diff --stat`: **empty** (clean).
* `bash scripts/regen_stage.sh C2xS3 2` (single-file mode, 11 s) changes **2 comment lines** of `Stage/C2xS3.lean` (the generator's module docstring was re-worded in R1; the committed file still has the old wording). Harmless; I restored the file. (F5)
* The whole chain is rebuilt by the full build (§8). Symbol/cokernel differential tests re-run after the merge: `bash scripts/run_symbol_tests.sh` → 5 × OK (11, 18, 5, 107, 68 symbols = oracle), `bash scripts/check_cokernels.sh` → 8 × OK (e.g. `S4 n=2 matrix 542 107 : free=0 tors=[2, 2, 2]`, `C2xS3 … [2, 2, 2, 2, 2, 4]`); outputs in `C10_data/symbol_tests.out`, `cokernels.out`.
* R1's timing claim, MEASURED in the full build (`Built SNFCert.BC.Stage.S4Parts.Lits (101s)`, `B (86s)`, `C (50s)`, `A2 (50s)`, `A1 (40s)`, `A3 (20s)`, glue `S4 (6.5s)`): critical path Lits → B ≈ 190 s on a cold container; R1 measured 136 s for the whole stage warm. Consistent in kind, not in absolute numbers (§8).

## 4. Q4 — R4: what do `Thm52Cross` and `PsiS3` say?

**`Roadmap/Thm52Cross.lean`** (3 theorems, 3-line proofs). In words: *"the abelian group presented by the 10×7 / 54×32 / 59×42 integer matrix `Data.Sparse.*.A` (rows = relations) is isomorphic to `BCModel 2 E`, the group computed inside Lean from the direct definition"*, obtained as `e1.trans (groupEquiv.trans e2.symm)` where `e1` is the existing `S3_sparse_group` (matrix ≃ explicit group) and `e2` the existing `BC2_S3` (model ≃ the same explicit group). The module docstring says exactly this ("two computations that happen to land on the same answer", "does NOT say … induced by Ψ"). **No over-claim in Lean.** JUDGEMENT: since both sides are finite abelian groups, the statement is equivalent to "the invariant lists agree" — a consistency check between two routes, as R4 §1 says. One wording point: `Data.Sparse.S3.A` is "Julia's matrix"; that it is *the Theorem 5.2 matrix* is trusted (Julia), as everywhere.

**`Roadmap/PresentedIso.lean`** (generic, 70 lines): `cokerEquivOfCert A₁ A₂ Q R P₁ P₂ M N h1 h2 h3 h4 : Coker A₁ ≃+ Coker A₂` from `A₁Q = P₁A₂`, `A₂R = P₂A₁`, `RQ = 1 + MA₂`, `QR = 1 + NA₁`. I re-derived: `x ↦ xQ` maps rowspan A₁ into rowspan A₂ (h1), `x ↦ xR` back (h2), and each composite is the identity modulo the row span (h3, h4). Correct; and it is a *theorem* (no `sorry`, standard axioms).

**`Roadmap/PsiS3.lean`**: `PsiS3.equiv : Coker A1 ≃+ Coker A2` with `A1 = toMat 26 11 Data.BCModelS3.A` (the model's matrix), `A2 = SparseMat.toMat 10 7 Data.Sparse.S3.A`, built by `cokerEquivOfCert` from six matrices (`PsiS3Data`, generated by the untrusted `scripts/r4_psi_s3.py`) and four `decide +kernel` equations `eq1…eq4`; `equiv_mk : equiv [x] = [x ᵥ* Q]`. Then
```
Roadmap.thm52_S3_psi_iso : Nonempty (Coker (SparseMat.toMat 10 7 Data.Sparse.S3.A) ≃+ BCModel 2 s3E)
Roadmap.thm52_S3_iso_BCModel : Nonempty (Coker (SparseMat.toMat 10 7 Data.Sparse.S3.A) ≃+ BCModel 2 s3E)
```
(`#check` output): **the two statements are literally the same type.** `thm52_S3_psi_iso` forgets the map (`Nonempty`), so as a *statement* it adds nothing to `thm52_S3_iso_BCModel`; its value is that its *proof term* goes through `PsiS3.equiv`, whose action on generators is `Q`.
*Is `Q` "induced by Ψ"?* I checked the content of `Q` independently: (i) R4's table of the 11 symbols equals `lake env lean --run SNFCert/BC/Dump.lean S3 2 symbols` line by line (x0,x1 = C₂ᵃ with β=(3),(3,3); x2,x3 = C₂ᵇ; x4–x8 = C₃ with β = (2),(4),(2,2),(2,4),(4,4); x9,x10 = C₂ᶜ); (ii) `Q` (printed in `PsiS3Data.lean`) sends `x0,x2,x9 ↦ c0`, `x1,x3,x10 ↦ c1`, `x4…x8 ↦ c2…c6`, i.e. "symbol ↦ column of its conjugacy-class representative", the natural map; (iii) for S₃ every abelian subgroup has prime order, so Ψ = id on the 11 symbols (R4 §4, easy to see: the only `H′ ≠ 1` below `H` is `H`). So `Q` is plausibly "Ψ followed by the passage to class representatives", **but the kernel only proves that `Q` induces an isomorphism**, not that it is the paper's map (R4 says so in §4 "Honest limits (a)": "any other labelling consistent with `A₁Q ∈ rowspan A₂` would give an equally valid certificate"). Over-claims (F1): the theorem name `thm52_S3_psi_iso` and its docstring "Ψ-induced isomorphism"; R4 §0 item 2 ("whose map on generators is Ψ"); `NOTES.md` ("explicit Ψ-induced isomorphism"). Suggested wording: "explicit isomorphism given by the certificate matrix `Q` (which is the symbol-to-class-representative map for S₃ where Ψ = id; that identification is read, not proved)".
**`Roadmap/Mobius.lean`**: `phi_psi`, `psi_phi` (Möbius inversion on a finite poset, any poset), `weisner_inf(_le)`, `lemma_2_1`, `lemma_2_1'`, `mu_map`. I compared `lemma_2_1` with the PDF text of Lemma 2.1 ("`G` finite abelian, `H″ ⊆ H′ ⊊ G`: `Σ_{H⊆G, H∩H′=H″} μ(H,G) = 0`"): same, and the Lean version is *more general* (any finite group; the hypothesis `H'' ≤ H'` is unused because the sum is then over the empty set). `lemma_2_1'`'s docstring says its `μ` "equals that of the subgroup lattice of `H` by `mu_map`": `mu_map` is proved in general, but its application to `Subgroup H ↪o Subgroup G` is not done anywhere (a pointer, not a claim of a theorem; F10).

## 5. Q5 — R6 `Modular/*`

*What `actionEquiv` states* (`#check`): `{R : Matrix (Fin m) (Fin n) ℤ} {P Q : Matrix (Fin n) (Fin n) ℤ} {X Y : Matrix (Fin m) (Fin m) ℤ} → R * P = X * R → R * Q = Y * R → P * Q = 1 → Q * P = 1 → Coker R ≃ₗ[ℤ] Coker R`, with `actionEquiv_mk : [v] ↦ [v ᵥ* P]`. Mathematically: if `P` and `Q` are mutually inverse integer matrices both carrying the relation lattice into itself, then `v ↦ vP` induces an automorphism of `ℤⁿ/rowspan R`. **Correct and the right general statement for "the action descends"**; `actionMap_mul` shows `P*Q` acts as "first P then Q" (row convention); the report's anti-homomorphism warning (§3) is the right trap to check. `certA_of_perm` is the cheap entrywise form for permutation matrices (`R r (τ c) = R (π r) c ⇒ R·permMat σ = permMat π·R`), proved (I read `mul_permMat`, `permMat_mul`).
*What the instances state* (`Data/P2R2N2L2.lean`, `P3R2N2L3.lean`): `certA0 : R * permMat sig0 = permMat pi0 * R` etc. for concrete 3×3 and 24×24 matrices and concrete permutations, `aut0 : Coker R ≃ₗ[ℤ] Coker R`; reduction: `Rk * Q = 0`, `S * Q = 1`, `1 − Q·S = Z·Rk` over `ZMod ℓ`; chain: `A0ᵀ·T = T·SB0` with `SB0` block upper triangular, `dims`, `invariant k`.
**Does this certify a well-defined `GL_r(𝔽_p)`-action? No — only the building blocks.** Not in Lean: (a) any mention of `GL_r(𝔽_p)` (grep: only a docstring in `Perm.lean`); (b) that the permutations `sig_i` come from matrices `g ∈ GL_r(𝔽_p)` acting on characters by `g^{-T}` (Python `bn.py`); (c) that the `sig_i` generate `GL_r(𝔽_p)` (Python BFS); (d) that the resulting `Coker R`-automorphisms satisfy the group relations; (e) that `R` is the relation matrix of `B_n(𝔽_p^r)` (T1, `bn.py`, validated against ≈ 20 Julia numbers — I re-ran the 31 Python tests: `Ran 31 tests in 8.318s OK`; `python3 -m scripts.modcert.check_all` → "all certificates verified" for all 20 files; regenerating `SNFCert/Modular/Data/P3R2N2L3.lean` and `P2R2N2L2.lean` with `export_lean` leaves `git diff` empty). In Lean, "action" means: *these particular permutations of the generators preserve the relation lattice*; it is a meaningful, true fact, but the group-theoretic reading is outside Lean.
**Not connected:** `norton` / `norton_adjoin` / `stable_of_mem_adjoin` are used in no other file (`grep -rln norton SNFCert` → `Norton.lean`, `Audit.lean`); no matrix instance of irreducibility exists in Lean (R6 T5/§7 admit this); the Modular tree imports only `Mathlib` and `SNFCert.Core`, so it is **not connected to `BC` / `BCModel` / `Declarative`** at all (R6 T1 says so); `M ⊗ 𝔽_ℓ` is formalised as `Kⁿ/rowspan(R mod ℓ)` (docstring of `Reduction.lean` says right-exactness is "not formalised"); only dimensions of composition factors are certified, not their isomorphism type or multiplicities (T9). `Modular/Data/P2R3N3L2.lean` is not imported by the root (too heavy); I compiled it by hand: `python3 scripts/memprof.py 900 lake env lean SNFCert/Modular/Data/P2R3N3L2.lean` → `rc=0 wall=111.2s peakAnon=5.28GB`.
**Over-claims in the report** (F2): (i) summary item 2 reads as if "7 certificates … PROVED sound in Lean"; the Lean *theorem* is general, but only **2** instances (`(2,2,2,2)`, `(3,2,2,3)`) exist in Lean (the report's §4.5 table is accurate); (ii) §6 Q2 "*PROVED* where the data is a dimension obstruction" rests on a textbook fact the author says was not re-read, and §4.3 "*PROVED by exhibition*" for `M ≇ St` is a Python trace computation — in the report's own vocabulary that is COMPUTED/READ, not PROVED. Other labels (MEASURED/COMPUTED/CONJECTURE) look right to me.
`Norton.lean` (`norton`): I read the statement: for `a` preserving every `ρ`-stable subspace, `ker a = K∙v`, `ker aᵀ = K∙w`, `v` spins `V`, `w` spins `V*`, every stable `W` is `⊥` or `⊤`. It matches the proof sketch in R6 §4.2; hypotheses are satisfiable (an `a` in the adjoined algebra).

## 6. Q6 — C9 `Declarative`, `mem_relB2`, `SideCondition`

I fetched the paper (`curl -sSL https://arxiv.org/pdf/2112.12801` → HTTP 200, 207 641 bytes, 19 pages; `pdftotext`) and compared §4 with `docs/spec/bc_definition.md` §1 and the Lean definitions:
| paper | spec §1 | Lean (`Declarative.lean`) | agrees? |
|---|---|---|---|
| (O) sequences up to reordering | β multiset | β stored as `sortBy lexLt` list | yes, assuming `lexLt` is a total order (unproved; C9 §"still trusted" 3) |
| (C) `(H,Y,β) = (gHg⁻¹, gYg⁻¹, β^g)` for all `g` | all `g ∈ G` (D2) | `declC`: `∃ s ∈ symbols, ∃ g ∈ T.elems, r = s − s.conj g` | yes |
| (V) `b₁+b₂ = 0` "for some characters `b₁, b₂` in β" | two *different* positions | `declV`: `∃ i j, i < j ∧ cadd (β i) (β j) = czero` | yes; **paper wording ambiguous** (a loose reading allows one entry with `2b = 0` and would kill every symbol with an order-2 character). The strict reading is the one validated by C8/NOTES against Julia's Theorem 5.2 on groups with order-2 characters (C₂×C₄: ℤ⁶×(ℤ/2)⁷). R4 reached the same conclusion from the paper's §6.5. |
| (4.1) `b₁ = b₂`: drop one copy | `declB2eq` positions `i<j` | `declB2eq`: `β.get i = β.get j`, `s − s.dropAt j` | yes (positions `i<j`, any two positions by (O)) |
| (4.2) `b₁ ≠ b₂`: `β₁ = (b₁−b₂, b₂, …)`, `β₂ = (b₁, b₂−b₁, …)`, `+ (H̄,Y,β̄)` unless some `b_i ∈ ⟨b₁−b₂⟩`, `H̄ = ker⟨b₁−b₂⟩`, `β̄ = β|_H̄` | `declB2a/b` | `declB2a` (some `b ∈ charSpan … [diff i j]`), `declB2b` (none; extra term `s.restrict (kernelOf s.H (diff i j))`) | yes. `side_condition_iff` + `declRelsP_eq` show the code's test equals the paper's "β̄ has/has no zero entry" |
*`mem_relB2`* (`#check`) is an **unconditional** `↔` over `D syms s r`: no hypothesis on `s`; the right-hand side uses `Fin s.β.length`-indexed positions, `Sym.diff`, `Sym.setAt` (re-sorts), `Sym.restrict`, `kernelOf`. I found no hidden assumption. *`side_condition_iff`* needs `s ∈ E.tab.symbols n` for a `GroupEnum E`, i.e. only that the symbol's characters are `isHom` characters of a subgroup closed under the table — true for every symbol of the model, so "for every group" is justified; its meaning is the mathematical statement `∀ x ∈ H, δ x = 0 → b x = 0` (`restrict_eq_czero_iff`, `mem_charSpan_iff`), a genuine improvement over tests.
**What `Declarative` still does not remove** (C9 admits (1)–(3); (4) is mine):
1. the relations quantify over `s ∈ T.symbols n`, the output of *code* (subgroup enumeration, centralisers, `ysOf`, `chars`, `msets`, `generates`): completeness/correctness of that list is checked only against the Julia oracle for S₃ (n=2,3), C₃, S₄, C₂×S₃ (re-run: 5 × OK, §3), not proved;
2. the helpers `conj, cadd, csub, restrictChr, charSpan, sortBy lexLt` are *the same code* as in the executable model: `lattice_decl` proves "loops = quantifiers", not "quantifiers = paper"; the `REVIEW:` docstrings are what a student has to read;
3. a relation naming a non-symbol silently loses that term (`genVec s = 0`, the `colOf` hole). For legal symbols this cannot happen in the (C), (V), (4.1) and `β₁, β₂` cases (the replaced entry keeps the span: `b_i = (b_i−b_j) + b_j`; `b_i − b_j ≠ 0` since `b_i ≠ b_j`); `H̄ = 1` forces case (a). So the hole is harmless *if the symbol list is complete* — which is item 1;
4. `genVec` uses the *first* occurrence of `s` in `syms`; C9 notes that "no repetition" is unproved. **New (mine):** `NegativeTestsC10.lean` §4 proves by `decide +kernel` that the symbol lists of S₃ (n=2, from `s3E`), S₄ and C₂×S₃ (`Stage.*.symsAll`, equal to `T.symbols 2` by `symbols_eq`) are `Nodup`.

## 7. Q7 — Mutation tests on the new code

**(a) In-place mutation of the real build, then `git checkout` (never committed):**
| # | mutation | command | result |
|---|---|---|---|
| 1 | dense `Data.S3.A` row 0, entry (0,1): `1 → 2` (`SNFCert/Data/Snf.lean`) | `lake build SNFCert.Instances` | **fails**: `Instances.lean:125:74: Tactic decide proved that the proposition … is false` (the `S3_dense_eq` line) |
| 2 | sparse `Data.Sparse.S3.A` row 0: `(1, 1) → (1, 2)` | `lake build SNFCert.SparseSmall` (and `SNFCert.Instances`) | **fails**: `SparseSmall.lean:32:45` (`S3_UA`) |
| 3 | Modular `P3R2N2L3.R` entry (0,0): `1 → 2` | `lake build SNFCert.Modular.Data.P3R2N2L3` | **fails** at `certA0, certA0', certA2, certA2', red_RQ`, and a kernel "application type mismatch" |
| 4 | S₄ stage literal `reps`: `[…3, 5, 6…] → […3, 4, 6…]` (`S4Parts/Lits.lean`) | `lake build SNFCert.BC.Stage.S4` | **fails** in `S4Parts.A1` and `A2` (`nw3_0_eq …`, 48 errors); `B`/`C` build (independent of `reps`) |
(`C10_data/mutation_runs.txt`.) After each run the file was restored with `git checkout`; the final tree builds (§8).
**(b) Permanent tests** `SNFCert/NegativeTestsC10.lean` (imported by the root; builds in ≈ 15 s; `#print axioms` of samples: `[propext]`, "does not depend on any axioms", standard): positive controls for the helpers; 12 falsifiability theorems for the R1 bridge (S₃: each of `A,U,V,D,Uinv,Vinv` dense side, `A`,`U` sparse side; S₄, C₂×S₃: `A`, both sides); 31 negative tests in all; `check = false` for the S₃ sparse certificate with each of the seven fields `A U V Uinv Vinv T d` corrupted; Modular: for `P2R2N2L2` and `P3R2N2L3` a changed `R`, a non-bijective/changed permutation, a changed `Q` (breaks `Rk·Q = 0` and `S·Q = 1`), changed `SB`, changed `A0` all violate the respective equation. One of my first choices (`Q` entry (0,0) in P3 for `S·Q = 1`) did **not** break the equation because that column of `S` is zero — the framework did not "prove" a false statement; I moved the bump to row 8 (where `S` has a 1).

## 8. Q8 — Full build, memory, warnings, axioms

```
rm -rf .lake/build     # Mathlib cache kept (scripts/cloud_bootstrap.sh ran first); nothing else running
python3 scripts/memprof.py 3000 lake build > fullbuild.log 2> fullbuild.memprof
[memprof] rc=0 wall=350.5s cpu=1126s peakRSS=30.90GB peakAnon=3.77GB peakFile=27.20GB maxHWM=8.17GB
Build completed successfully (9114 jobs).
```
* `peakRSS` double-counts the shared, file-backed Mathlib mapping across parallel `lean` processes (as R1 §6 explains); the number that matters is **peakAnon = 3.77 GB** (R1: 3.95 GB). Largest single process HWM 8.17 GB (mostly the mapped `.olean`s).
* R1 reported 235.4 s wall for the same command inside an 8 GB cgroup; I measured **350.5 s** on a freshly bootstrapped container (cold page cache, no cgroup). I attribute the difference to machine state, not to the code (JUDGEMENT; I did not re-run the clean build). A second build after restoring my mutations (not a clean build): `wall=203.8s cpu=468s peakAnon=3.73GB`, 9115 jobs, green, with `NegativeTestsC10` included.
* Slowest modules (log): `S4Parts.Lits` 101 s, `S4Parts.B` 86 s, `Stage.C2xS3` 64 s, `Data.Sparse.S6` 57 s, `Modular.Data.P3R2N2L3` 50 s, `S4Parts.C` 50 s, `S4Parts.A2` 50 s, `SparseInstances` 44 s; `Instances` 15 s, `InstancesC2S3` 18 s (vs 115 s / 177 s in R1's baseline: confirmed, §1.3).
* **Warnings:** `grep -c "warning:" fullbuild.log` = 2241 lines: 2104 × "This line exceeds the 100 character limit" (generated data: `Data/Sparse/S6` 735, `Data/C2S3` 320, `Stage/S4Parts/Lits` 174, `Data/Snf` 168, …), the rest style/deprecation lints (`simp at` flexible, `if_pos` deprecated, unused simp args, `show`, header). `grep -c error` = 0. No `sorry`.
* **Axioms:** `C10_data/axioms_full_build.txt` (77 lines from the build log): 73 × `[propext, Classical.choice, Quot.sound]`, 4 × `[propext]` (`S4cert_corrupt_check`, `S6cert_corrupt_check`, `Stage.C2xS3.symbols_eq`, `Stage.S4.symbols_eq`, the ones C1/C7 already reported); 0 containing `sorryAx`, `ofReduceBool`, `native`. Headline theorems: `coker_equiv_pi_zmod, coker_equiv_free_prod_torsion, Certificate.sound, S3_group, S4_group, C2S3_group, SparseCertificate.sound, S{3,4,5,6}_sparse_group, A5/D5/D7 …, BC2_S3, BC2_C2S3, BC2_S4, Stage.*.rows_eq, rowLattice_dropTrivialRows, BCModel.equivRaw, lattice_decl, equivDecl, mem_charSpan_iff, side_condition_iff, subgroups_spec, closure_spec, symbol_spec, declRelsP_eq, equivDeclP, thm52_*_iso_BCModel, thm52_S3_psi_iso, phi_psi, psi_phi, lemma_2_1, mu_map, Modular.actionEquiv, norton, …` — all standard. Additional (my scratch file): `S3_check, S4_check, C2S3_check, check_of_dense, toMat_toDense, check_parts, S3_UAV, PsiS3.equiv` standard; `S*_dense_eq` `[propext]`; `mem_relB2` `[propext, Quot.sound]`.
* `grep -rnE "\b(sorry|native_decide|unsafe|implemented_by|partial)\b|^axiom |@\[extern" SNFCert --include=*.lean | grep -v "^SNFCert/Spike\|^SNFCert/Toy"` → one hit, a docstring (`Sparse/Defs.lean:8`, "no `partial`").
* Reachability: `SNFCert.lean` imports 68 of 87 modules; not imported: `BC/AuditC8Main`, `BC/Dump`, `BC/StageGen` (scripts), `Modular/Data/P2R3N3L2` (heavy, hand-checked above), `Toy`, `Spike/*`.

## 9. Findings, ranked (none changes a theorem)
| id | sev. | finding | where | suggested fix |
|---|---|---|---|---|
| F1 | medium (over-claim) | `thm52_S3_psi_iso`: same Lean type as `thm52_S3_iso_BCModel`; "Ψ-induced" is not proved (the kernel certifies the matrix `Q`, whose identification with Ψ∘class-rep is read). Also in R4 §0 item 2 and `NOTES.md` R4 paragraph. | `Roadmap/PsiS3.lean` (name + docstring), `docs/reports/R4_formal_roadmap.md`, `NOTES.md` | reword to "explicit isomorphism given by the certificate `Q`; for S₃ (Ψ = id) `Q` is the symbol→class-representative map (read from the structure, not proved)"; keep the theorem name or rename it in a separate, reviewed commit |
| F2 | low-medium (over-claim) | R6: Lean "action" = certified permutations preserving a lattice; no `GL_r(𝔽_p)`, no link to `B_n`/`BC`; Norton unused; two "PROVED" labels that are COMPUTED/READ | `docs/reports/R6_modular_certificates.md` §0 item 2, §4.3, §6 Q2 | reword; keep T1/T5 prominent in the write-up |
| F3 | low | `scripts/audit_reparse.py` (C5's independent re-parse) crashes with `ValueError: invalid literal for int() with base 10: 'Int.negSucc'` on the committed `Data/Snf.lean` / `Data/C2S3.lean` since R1's `--ctor` | `scripts/audit_reparse.py:34` | added `scripts/audit_reparse_ctor.py` (wrapper, original untouched); a one-line regex in the original would be the permanent fix |
| F4 | low (hygiene) | a compiled `scripts/__pycache__/audit_bc_py.cpython-313.pyc` is tracked and was *modified* by the merges, although `.gitignore` now lists `__pycache__/` and `*.pyc` | repo root | `git rm --cached scripts/__pycache__/*.pyc` |
| F5 | low | committed `Stage/C2xS3.lean` is not what the current generator prints (2 comment lines) | `Stage/C2xS3.lean`, `StageGen.lean` | regenerate (`bash scripts/regen_stage.sh C2xS3 2`) |
| F6 | low (stale docs) | `NOTES.md` "Layout (all Lean files are imported by `SNFCert.lean`, except Toy/Spike)" is false (also `BC/AuditC8Main, Dump, StageGen, Modular/Data/P2R3N3L2`); `CLAUDE.md` "≈ 4 min and 7-10 GB RAM … never run two builds at once" and `R0_common.md` "8–12 GB" predate R1 (private peak now ≈ 4 GB; two builds in parallel are still imprudent); NOTES R5 paragraph says arXiv was not reachable (403) while R4/R6 and I fetched it (200) | `NOTES.md`, `CLAUDE.md`, `tasks/R0_common.md` | update sentences |
| F7 | info | R1's 235 s/8 GB-cgroup numbers were not reproduced as such (350 s cold, 3.77 GB private); no code issue | – | quote both in the write-up |
| F8 | info | `lemma_2_1'` docstring points to `mu_map` for "μ of Subgroup H = μ of Subgroup G" but the instance is not proved | `Roadmap/Mobius.lean:195` | state it as a pointer or prove for `Subgroup H ↪o Subgroup G` |
| F9 | info | `S3_UUinv` etc. exist both in `SNFCert` (dense, `= 1` over `Matrix`) and `SNFCert.Sparse` (`checkUUinv = true`); names are legal but confusable | `Instances.lean`, `SparseSmall.lean` | none needed; mention in the write-up |

Minimal fixes I committed (separate commits, no statement touched): `d069630` (new test file + root import line), `c0c16f0` (F3 wrapper), `b1de8e8` (symbol `Nodup` tests). F1, F2, F4–F6, F8 are left to the owners because they edit files outside this task's remit or change names.

## 10. What I could not verify / did not do
* **The meaning gap is unchanged**: nothing audited here proves that Julia's `A` is the relation matrix of the paper's Theorem 5.2, that Theorem 5.2 equals the direct definition, or that `T.symbols n` is the paper's symbol set (completeness of `subgroups` / `chars` is unproved; only oracle agreement for 5 cases).
* I did not re-derive the **mathematics** of R4's critical reading (§6 gaps, 16 errata) or its Python checks (`scripts/r4_*.py`, 17 `(G,n)`); I read §1, §4 and the Lean files only. I did not run `scripts/r4_psi_s3.py`.
* R6: I re-ran the Python tests and checkers and regenerated two Lean data files, but did **not** audit `bn.py` against the paper's definition of `B_n(𝔽_p^r)` (T1/T2), the Steinberg-module reading (T6), or the `p=3` character computation (T8). The other certificate files (no Lean instance) are checked only by Python.
* C9: I did not re-read all ≈ 1 500 lines of `SideCondition.lean`/`SymbolFacts.lean` proofs (Lean checks them); I read the statements of `mem_relB2`, `side_condition_iff`, `declRelsP_eq`, `equivDecl`, and the definitions of `Declarative.lean`. T4 (independence of the enumeration order) is, as C9 says, not attempted.
* R1: the scaling estimates for A₅/S₅ (§5 of its report) and the "tree table / hash dedup" prototypes (`experiments/R1/`) are CONJECTURE/scratch and were not examined. Memory behaviour inside an 8 GB cgroup was not reproduced.
* I did not run a clean build twice, so the 350 s vs 235 s difference is not explained by measurement.
* Time-box: ≈ 3 h wall-clock including ≈ 25 min of builds.

## 11. Commands (reproduction)
```
export PATH="$HOME/.elan/bin:$PATH"; bash scripts/cloud_bootstrap.sh
git diff --name-status e261bba HEAD | grep -v '^A'
git diff --quiet e261bba HEAD -- SNFCert/Core.lean SNFCert/Torsion.lean SNFCert/Checker.lean SNFCert/Sparse SNFCert/BC/Model.lean SNFCert/BC/Group.lean SNFCert/BC/Char.lean SNFCert/Presentation.lean
python3 scripts/export_snf.py --ctor certs/snf_certificates.txt /tmp/Snf.lean && cmp /tmp/Snf.lean SNFCert/Data/Snf.lean        # likewise C2S3
bash docs/reports/C10_data/make_olddata_check.sh /tmp/OldData.lean                                         # Lean: old data == new data
lake env lean docs/reports/C10_data/Statements_and_axioms.lean                                              # #check/#print axioms of the statements
bash scripts/regen_stage.sh S4 2 split && git status --short                                                # clean
python3 -I scripts/audit_reparse_ctor.py C2xS3=certs/c2s3_certificate.txt
python3 scripts/memprof.py 3000 lake build                                                                 # Q8 (after rm -rf .lake/build)
bash scripts/run_symbol_tests.sh; bash scripts/check_cokernels.sh
python3 -m unittest scripts.modcert.tests.test_validate_bn scripts.modcert.tests.test_cert_a scripts.modcert.tests.test_cert_b_st_chars
python3 -m scripts.modcert.check_all
lake build SNFCert.NegativeTestsC10
```
