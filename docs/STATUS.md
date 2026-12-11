# STATUS — the canonical status sheet (what is proved and what is not)

**Date:** 2 Dec 2026 (updates the sheet of 22 Nov; translated from Spanish on 2 Dec 2026, the Spanish original is in the git history). The Lean sources are those of
commit `4e4174f` plus four comment-only edits; everything added since is documentation and the rewritten report. Written by Claude (an AI) reading the
code; reviewed by the student. **Rule:** every living document (`README.md`, `TRUST.md`, `docs/guide/`, `paper/writeup.tex`, comments) must agree with this
sheet. If the code changes, change it here first. The reports in `docs/reports/` are historical and may say something else: this sheet is right.
The map of the documentation is [`docs/README.md`](README.md).

"Proved" here means: it compiles under `lake build`, with no `sorry` and no `native_decide`, and `#print axioms` gives only `propext`, `Classical.choice`,
`Quot.sound` (or a subset).

The later source texts are [Tschinkel, 3 May 2022](https://math.nyu.edu/~tschinke/papers/yuri/21bcn/bcn.pdf) and [Zhang, 15 January 2024](https://zhijiazhangz.github.io/bcn.pdf).
Their pp. 5–8 distinguish the full group from `BC_n(G)^nontriv` and give (B) with an equal-character case split. The model uses the nontrivial quotient.
The operational `RelB` agrees with that case-split presentation by a manual argument, not a Lean theorem. The literal single formula in arXiv v1 gives a different group for `C₃`, `n = 2` (`ℤ ⊕ ℤ/2` instead of `ℤ`); see the worked presentation in `paper/writeup.tex` and `scripts/bn_variants_check.py`.
This comparison does not claim that the full later PDFs were checked.

## 1. Object and convention

* Paper: Tschinkel–Yang–Zhang, *Combinatorial Burnside groups*, arXiv:2112.12801. The object in Lean is the group of **arXiv version v1 (Dec. 2021), in degree
  `n ≥ 1`**, with symbols `(H, Y, β)` where `H ≠ 1`.
* Out of scope: `n = 0` (the Lean quotient is `0`; the paper treats degree zero separately; **decision of the student, 28 Nov 2026: it is left out and declared as
  a limit**) and the trivial-`H` sector of the 2022 and 2024 PDFs identified above.
* Relations: (C) conjugation, (V) vanishing (read by **positions**), (4.1), (4.2) with the term `Θ₂`. The paper's relation (4.3) is not imposed (the paper gives it as
  a consequence; nobody has checked that here).
* Matrix convention: columns = generators, **rows = relations**; `Coker A = ℤⁿ / rowSpan A`.

## 2. The three layers

| layer | what it is | main statements |
|---|---|---|
| 1. Certificates | `U·A·V = D` with integer inverses ⇒ `Coker A ≃+ ℤ^r × Π ℤ/dᵢ` | `coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`, `Certificate.sound`, `SparseCertificate.sound` |
| 2. Executable model | `BCModel n E`: `BC_n(G)` computed from the table of a `GroupEnum` (all symbols, (C) for every `g`) | `BC2_S3`, `BC2_C2S3`, `BC2_S4`, `BC2_A5`, `BC2_C3_generic` |
| 3. Abstract definition and bridge | `FreeSym G n ⧸ relBC true` with Mathlib subgroups and characters into `Circle` | `theorem52`, `bridge_general`, `abstract_of_model`, `BC2_*_abstract` |

## 3. What is proved

**Layer 1.** Theorems 1 and 2 (`SNFCert/Core.lean`, `Torsion.lean`); the dense and the sparse checker, with soundness; the commands `#snf_cert` (with `target`, `strict`),
`#bc_cert`, `#bc_auto`.

**Certificates of Julia's matrices** (the presentation of Theorem 5.2; the theorem is about **the matrix**):

| group | matrix | cokernel | linked to `BCModel` in Lean? |
|---|---|---|---|
| S₃ | 10×7 | ℤ/2 | yes (`thm52_S3_iso_BCModel`) |
| S₄ | 54×32 | (ℤ/2)³ | yes (`thm52_S4_iso_BCModel`) |
| C₂×S₃ | 59×42 | (ℤ/2)⁵×ℤ/4 | yes (`thm52_C2S3_iso_BCModel`) |
| A₅ | 45×26 | (ℤ/2)³ | yes (`thm52_A5_iso_BCModel`) |
| D₅ | 26×16 | (ℤ/2)² | yes (`thm52_D5_iso_BCModel`; table read from `data/crossmore/`) |
| D₇ | 50×29 | (ℤ/2)²×ℤ/4 | yes (`thm52_D7_iso_BCModel`; same) |
| S₅ | 142×68 | (ℤ/2)⁶×ℤ/4 | **no** (only the matrix) |
| S₆ | 591×259 | (ℤ/2)³¹×(ℤ/4)³×ℤ/8 | **no** (only the matrix) |

The "yes" rows are group isomorphisms obtained because the two sides were computed separately and give the same group; there is no general theorem connecting Julia's
matrix with `BCModel`.

**Layer 2: `BC₂(G)` from the definition (model)**, `n = 2`:

| theorem | group | symbols × rows of the model |
|---|---|---|
| `BC2_S3` | ℤ/2 | 11 × 26 |
| `BC2_C2S3` | (ℤ/2)⁵×ℤ/4 | 68 × 163 |
| `BC2_S4` | (ℤ/2)³ | 107 × 542 |
| `BC2_A5` | (ℤ/2)³ | 209 × 2939 |
| `BC2_C3_generic` | ℤ | 5 symbols |

Tests of the model (these are not statements about `BC_n(G)`): for C₃×C₃ and C₂×C₄ (`n = 2`, 64 and 68 symbols) the kernel checks the group table, the character
count, the equivalence of the two descriptions of the `Θ₂` condition, and that the rows are in range (`SNFCert/BC/AuditC8.lean`, 22 Nov). They do not prove the
**sign** of `Θ₂` (there is no Julia oracle for these two groups; see `docs/reports/audit_2026_11_22.md`).

**Layer 3.**
* The abstract definition `Sym`, `FreeSym`, `relBC` for every finite `G` and every `n` (`Roadmap/Thm52Sym/Rel/Conj.lean`).
* Weisner's lemma (`lemma_2_1`, `lemma_2_1'`), Möbius inversion (`Psi_Phi`, `Phi_Psi`), `lemmaB`.
* **Theorem 5.2**: `theorem52 : FreeSym ⧸ relBC true ≃ₗ[ℤ] FreeSym ⧸ relBC false` (BC ≅ BC′), induced by `Ψ` (`theorem52_mk`, `theorem52_symm_mk`).
* `BCprime_decomp`: decomposition of `BC′` by classes `[H, Y]` (the **weak form** of (5.2)).
* **Lemma 5.1 and the strong form of (5.2)** (22 Nov, `SNFCert/Roadmap/Lemma51*.lean`, standard axioms only): `lemma51 : Blk n [H,Y] ≃ₗ[ℤ] B_n(H)/(C_{(H,Y)})`
  (for `H ≤ Y ≤ C_G(H)`, `H ≠ 1`), `BCprime_strong : BC′_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})` and `BC_strong : BC_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`
  (product over the classes that contain symbols, a finite one). **With the operational `B_n(H)`** (`RelB`: (V), (D), (B) for non-zero entries; the proof of Lemma 5.1 and
  Julia's `bn_quotient`, not the single-formula (B) of arXiv v1; see the source comparison above). That choice was **approved by the student on 22 Nov 2026** (packet R154, R155 and R156); compared with
  KPT [7]: it agrees with their `k = 2` subsystem; KPT's relations with `k ≥ 3` for `B_n` remain uncompared.
* Pontryagin duality for "β generates H^∨"; completeness of the characters (B3) and the subgroups (B4) of the model.
* **General bridge** `bridge_general`: `FreeSym G n ⧸ relBC true ≃+ BCModel n E` for every `GroupEnum E` and every `n`; `bridge_general_prime`, `abstract_of_model`,
  `BCModel_enum_independent`.
* Abstract corollaries (`SNFCert/AbstractExamples.lean`, `BridgeGeneral.lean`): `BC2_S3_abstract_general`, `BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract` and
  their `BCprime2_*` versions.
* `DpCerts`: the formula of §6.2 for `p ∈ {5,7,11,13,17,19,23,29,31}`, **only for the presentation `Q_p`** (not for `BC₂(D_p)`), and `Q5_iso_D5`.
* Modular (`SNFCert/Modular/`, research material): certificate format, Norton's criterion, the instances `(2,2,2)` and `(3,2,2)`.

## 4. What is NOT proved

1. That Lean's abstract definition (`Sym`, `relBC`, `theta`) is the paper's: it is a human reading (`REVIEW:`).
   **Guided review by the student, finished on 2 Dec 2026** (`docs/reports/guided_statement_review_2026_11_11.md`, branch `codex/review-statements-2026-11-11`; verdict per entry, with scope
   and date, in `docs/guide/research/review_packet.md`): the **160 numbered entries** of the packet and the **14 rows** of its Appendix A carry the student's written approval of the
   **mathematical description** of each statement or definition: 11 Nov, the symbols of the model (M1); 16 Nov, the relation (B2) with (4.1) and `Θ₂` (M3) and the quotient `ℤᴺ/rowSpan` (M4);
   22 Nov, the operational `B_n(H)`, `(C_{(H,Y)})` and `B_n(H)/(C_{(H,Y)})` (R154–R156); 28 Nov, leaving `n = 0` out and keeping `strict`; and on 2 Dec everything else: (C) and (V) (M2), the enumerators (M5),
   the abstract definition (M6, M7), the model ↔ abstract dictionary (M8), the lemmas that equate (4.2) with `relB2` (M9), the statement of the general bridge (M10), `Certificate.sound` and the
   certificate types (M11), the commands and the group from a table (M12–M14), completeness of characters and subgroups (M15), the whole of Lemma 5.1, the entries grouped by file (declarative reading,
   lemmas of `#snf_cert`, Pontryagin, the bridges for (C), (V), (4.1), `Ψ`/`Φ`, concrete examples for S₃, S₄, C₂×S₃, A₅, D₅, D₇), the presentation `Q_p` of the `D_p` formula and the modular part.
   **What those approvals are NOT:** they are not about the Lean proofs; they do not cover the correctness of the command elaborator code or of the data files; the `Q_p` part and the modular part are
   research material (the presentation `Q_p` comes from an unreviewed AI theory report); and the `μ` of `Subgroup G` that `Phi` uses is not proved equal to the paper's (the agreement on `[K,H]` was not formalised).
   Each block was approved after a guided explanation and, in several, after running the model's functions on S₃ and C₃×C₃ or printing axioms (record in the guided-review file).
   Separately, on 2 Dec 2026 the student approved the new documentary explanation of `RelB` (R154, "nota posterior" in the packet): what arXiv v1 and the PDFs of 2022 and 2024 print for (B), its manual equivalence with `RelB`, and the example `C₃`, `n = 2`.
   The basis is Claude's reading of those texts, not the student's own; the approval does not cover Lean proofs, and the equivalence and the example are not Lean theorems. The approval of 22 Nov is unchanged.
2. **Linking Julia's block matrices to `B_n(H)/C_{(H,Y)}`** (L12): Lemma 5.1 and the strong form of (5.2) have been proved in the abstract since 22 Nov, but for no group has the identification of Julia's matrices
   (classes `[H,Y]`, stabilisers and their action on `Ĥ`) with `BnQuot` been given. That is why S₅ and S₆ remain theorems about Julia's matrices only.
3. The `D_p` formula for every `p` and for `BC₂(D_p)`; the rest of the table of §6; Prop. 6.2, (6.1), the ring structure.
4. `n = 0` (excluded by decision of the student, 28 Nov 2026) and the 2022/2024 trivial sector (§1).
5. Independence of the **matrix** or of the certificate from the enumeration order (only of the group).
6. Uniqueness of the invariant factors (with `strict` the divisibility chain is proved, not uniqueness). **Decision of the student, 28 Nov 2026:** `strict` is kept as it is and the difference is declared: Lean guarantees
   `Coker A ≃ ℤ^r × Π ℤ/dᵢ` with `d₀ ∣ d₁ ∣ …`, but not that this list is *the* canonical Smith normal form (another list with the same chain is not excluded by the theorem).
7. For a group read from a file (`#bc_cert`, `#bc_auto`): that the table is the group the user wants.
8. Modular: that the Python matrix is `B_n(𝔽_p^r)` (numerical validation only).
9. Whether the relations with `k ≥ 3` of Kontsevich–Pestun–Tschinkel [7] change `B_n(H)` (the operational `B_n(H)` agrees with their case `k = 2`, derived by hand), and what the literal (B) of §3 of the paper
   means (a question to the authors, unanswered).

A saved idea for attacking 2 without Lemma 5.1: OQ-A11 in `docs/guide/research/open_questions.md`.

## 5. Evidence that is not proof

* Three independent implementations of the direct definition agree: Julia (`bc_direct`), the Lean model and `scripts/bc_direct_indep.py` (third oracle; 23 of 23 values, up to A₆; 11 cases in the gates).
* Audits: C5, C8, C10 (different Claude sessions), two by GPT/Codex (4–5 Nov), a Claude review and a Codex audit of 10–11 Nov (`docs/reports/review_2026_11/`).

## 6. Checks

* `lake build` and `bash scripts/ci.sh`: **15 gates** (independent certificate audit, build, forbidden tokens, axioms, Python suites, layers, REVIEW packet coverage, third oracle, data dependencies, `#bc_auto` cache tests,
  `target` axiom test, kernel-off test, downstream project, negative test of the downstream gate, rebuild-on-data-change test).
* **Full gate run, 2 Dec 2026**, on the student's machine, on commit `a6182d0` (machine otherwise idle): `bash scripts/ci.sh` ends with **ALL GATES PASSED (14 of 14)** in 332 s in all: `lake build` succeeded
  (9070 jobs, 199 s; it recompiled the modules affected by the comment edits and reused the rest of the cache, so it is **not** a cold build), the axioms gate covered 248 declarations (236 with exactly the three
  standard axioms, 12 with a subset), and the other 12 gates passed. Earlier the same day, on the previous sources (`4e4174f`), `lake build` succeeded and `lake env lean SNFCert/Axioms.lean` ran in 28 s,
  and a first CI run passed 14 of 14.
* **Final run, 11 Dec 2026**, on the student's Mac, on commit `987a5d1` (the tree with the final write-up; no Lean, Julia or data changes since `ac4c0b7`): `lake build` succeeded (9253 jobs) and `bash scripts/ci.sh` ended with **ALL GATES PASSED (15 of 15)**; the axioms gate again covered 248 declarations (236 with exactly the three standard axioms, 12 with a subset).
* **Cold build**, measured on 2 Dec 2026 on the student's Mac from a clean clone of `master` at `b8e5b8f` (no `.lake`): Mathlib cache 46 s and `lake build` 2046 s (≈ 34 min, 9253 jobs, swap in use; a single run),
  followed by `lake env lean SNFCert/Axioms.lean` without errors. A warm `lake build` takes about 2 min; an earlier measurement on a 4-core cloud machine gave ≈ 6 min.
* `SNFCert/Axioms.lean` prints 59 lines `depends on axioms`: 53 with exactly `propext, Classical.choice, Quot.sound` and 6 with only `propext` (negative tests of corrupted certificates and a stage lemma);
  none with `sorryAx` or `Lean.ofReduceBool`.
* Toolchain: Lean `v4.35.0`, Mathlib `v4.35.0`.
* Julia: `JuanCaGC/combinatorial-burnside-groups`; `main` at `b13a14c` (17 Nov: exact arithmetic in `cokernel_group`, correction M2 in `bc/REPORT.md`, raw agent logs kept out of the tree). The certificates in
  `certs/` were generated with `055d1b5`; the group they present does not depend on later improvements. Measurements of numerical behaviour: `docs/reports/numerical_analysis_julia_snf.md`.

## 7. Fixed vocabulary

| use | do not use |
|---|---|
| "model" / `BCModel` | "the definition" alone when speaking of the executable code |
| "abstract definition" / `FreeSym ⧸ relBC true` | "R7" without explanation (it is the name of a task) |
| "certificate of Julia's matrix" | "`BC₂(S₅)` proved" |
| "Theorem 5.2 (BC ≅ BC′)" and "Lemma 5.1 and the strong form of (5.2), in the abstract" | "Theorem 5.2 complete" without saying that Julia's matrices are not linked to the blocks `B_n(H)/(C_{(H,Y)})` (L12) |
| "proved from the model" + "transferred to the abstract definition" | "proved from the paper" |
