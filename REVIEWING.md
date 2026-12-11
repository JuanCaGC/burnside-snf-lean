# REVIEWING.md — a guide for whoever reviews this project

Written on 2 Dec 2026 by an AI assistant (Claude) at the author's request, from the state of the repository; the facts were checked
against the tree on that date (`master` at `a6182d0`; its Lean sources are those of `4e4174f` plus four comment-only edits). The author is Juan Camilo González C. (NYU Courant, MATH-GA 2650).
Where a number was not re-measured, this file says so. The canonical status sheet is [`docs/STATUS.md`](docs/STATUS.md); a map of all the documentation, with each document labelled current or historical, is [`docs/README.md`](docs/README.md).

The later source texts are [Tschinkel, 3 May 2022](https://math.nyu.edu/~tschinke/papers/yuri/21bcn/bcn.pdf) and [Zhang, 15 January 2024](https://zhijiazhangz.github.io/bcn.pdf).
Their pp. 5–8 distinguish the full group from `BC_n(G)^nontriv` and give (B) with an equal-character case split. The model uses the nontrivial quotient.
The operational `RelB` agrees with that case-split presentation by a manual argument, not a Lean theorem. The literal single formula in arXiv v1 gives a different group for `C₃`, `n = 2` (`ℤ ⊕ ℤ/2` instead of `ℤ`); see the worked presentation in `paper/writeup.tex` and `scripts/bn_variants_check.py`.
This comparison does not claim that the full later PDFs were checked.

## 1. What this is, in one paragraph

For a finite group `G`, the *combinatorial Burnside group* `BC_n(G)` of Tschinkel–Yang–Zhang ([arXiv:2112.12801](https://arxiv.org/abs/2112.12801)) is a
finitely presented abelian group, so its structure is read off the Smith normal form of an integer relation matrix. Julia/OSCAR computes that form (untrusted);
Lean checks it (`U·A·V = D` with integer inverses ⇒ `ℤⁿ/rowspan A ≅ ℤ^r × ∏ ℤ/dᵢ`). The project has four layers: (1) the certificate checker and its soundness
theorems; (2) an executable model of `BC_n(G)` from which `BC₂` is proved for `S₃, C₂×S₃, S₄, A₅`; (3) an abstract definition with Mathlib subgroups and characters,
Theorem 5.2 of the paper (`BC ≅ BC′`) and a general bridge model ↔ abstract definition; (4) Lemma 5.1 and the block form
`BC_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`. The report is `paper/writeup.tex` (9 pages; the PDF is not versioned, see §7).

## 2. What is claimed, and what is not

* **Proved** (kernel-checked; no `sorry`, no `native_decide`, axioms `propext`, `Classical.choice`, `Quot.sound` only, in the modules reachable from `SNFCert.lean`): the cokernel theorems,
  `Certificate.sound`, eight certificates of Julia's matrices (`S₃, S₄, C₂×S₃, A₅, D₅, D₇, S₅, S₆`), `BC₂` for four groups from the model, `bridge_general`, `theorem52`, `lemma51`, `BC_strong`.
* **Not proved** (the list that matters most): (a) that the abstract definition says what the paper says (a human reading; the author approved the mathematical description of the definitions on 2 Dec 2026, see §5, but that is not a proof); (b) for **no** group is it proved that Julia's block matrix
  presents `B_n(H)/(C_{(H,Y)})`, so for `S₅` and `S₆` the Lean theorems are about Julia's matrices, not about `BC₂`; (c) degree `n = 0` (left out by decision); (d) uniqueness of invariant factors (`strict` proves
  the divisibility chain only). Full list: [`docs/STATUS.md`](docs/STATUS.md) §4 and [`TRUST.md`](TRUST.md) §4.
* The relations of `B_n(H)` follow the *operational* reading of the proof of Lemma 5.1 (and of Julia's `bn_quotient`), not the single-formula relation (B) printed in §3 of arXiv v1; the later case-split version agrees with the operational presentation by a manual argument. This is a recorded decision of the author ([`TRUST.md`](TRUST.md) §2, packet entry R154).

## 3. Verify it in a few minutes

From the repository root (Lean `v4.35.0` through `elan`; Mathlib `v4.35.0`):

```bash
lake exe cache get        # downloads Mathlib's compiled files (first time only)
lake build                # expect: "Build completed successfully (9253 jobs)", 0 errors
lake env lean SNFCert/Axioms.lean   # expect 59 lines "... depends on axioms": 53 with [propext, Classical.choice, Quot.sound], 6 with only [propext] (negative tests, one stage lemma); none with sorryAx
bash demo/run_all.sh      # 5 demos, ≈ 20 s: three end with "exit 1" ON PURPOSE (they show rejected certificates)
bash scripts/ci.sh        # 15 gates; expect "CI: ALL GATES PASSED" (tens of minutes; the last gate rebuilds modules)
```

What was run on 2 Dec 2026 on the author's Mac: (1) `bash scripts/ci.sh` on `master` `a6182d0` with the machine otherwise idle: `CI: ALL GATES PASSED`, 332 s in all, including an incremental `lake build` (9070 jobs, 199 s) and the axioms gate (248 declarations: 236 with exactly the three standard axioms, 12 with a subset); (2) a **cold build from a clean clone** of `master` `b8e5b8f` (no `.lake` at all): `lake exe cache get` 46 s, then `lake build` **2046 s (≈ 34 minutes)**, "Build completed successfully (9253 jobs)", then `lake env lean SNFCert/Axioms.lean` without errors. The cold build took much longer than the ≈ 6 minutes measured earlier on a 4-core cloud machine; swap was in use on the Mac during the run, and it was a single run. `lake build` prints about 7000 warnings and no error: 6539 are "line exceeds 100 characters" (style), 91 are `maxHeartbeats` notices (88 of the 94 `set_option maxHeartbeats` lines of the library are in generated data and stage files, on purpose), the rest are style or deprecation notices.
The axioms gate audits 248 declarations: 236 with exactly the three standard axioms and 12 with a subset.
On 11 Dec 2026, on `987a5d1` (the tree with the final write-up), `lake build` succeeded (9253 jobs) and `bash scripts/ci.sh` passed all 15 gates (same 248 declarations: 236 and 12).

## 4. Where to look (in this order)

| file | what it holds |
|---|---|
| `SNFCert/Core.lean`, `Torsion.lean` | `rowSpan`, `Coker`, Theorem 1 (`coker_equiv_pi_zmod`) and Theorem 2 (`coker_equiv_free_prod_torsion`) |
| `SNFCert/Checker.lean`, `SNFCert/Sparse/` | `Certificate.check`, `Certificate.sound`; the sparse checker and its soundness |
| `SNFCert/BC/Model.lean` | the executable model: `Sym`, `relC`, `relV`, `relB2`, `relationRows`, `BCModel` (statements with `REVIEW:` docstrings) |
| `SNFCert/Roadmap/Thm52Sym.lean`, `Thm52Rel.lean`, `Thm52Conj.lean` | the abstract definition of `BC_n(G)` (about 150 lines to read) |
| `SNFCert/Roadmap/BridgeGeneral.lean` | `bridge_general`: abstract `BC_n(G)` ≃ model, for every enumerated finite group and every `n` |
| `SNFCert/Roadmap/Lemma51Def.lean`, `Lemma51Assembly.lean` | the operational `B_n(H)` and `BC_strong` |
| `SNFCert/Axioms.lean` | `#print axioms` of the main theorems |
| `paper/writeup.tex`, [`docs/STATUS.md`](docs/STATUS.md), [`TRUST.md`](TRUST.md), [`docs/guide/research/review_packet.md`](docs/guide/research/review_packet.md) | the report; what is proved; what is trusted; one entry per `REVIEW:` statement with its verdict |

## 5. Size and authorship, plainly

Of the 184 modules reachable from `SNFCert.lean` (≈ 81 000 lines), about 65 400 lines are **generated** (`SNFCert/Data/`, `SNFCert/BC/Stage*`: list literals produced by scripts and re-checked by the kernel; never edited by hand).
The other ≈ 15 600 lines are Lean sources, almost all written by an AI assistant (Claude) in coding sessions, from briefs and decisions of the author; OpenAI Codex ran audits, made some edits in the review branch and assisted a guided review of the statements.
The contribution record is `NOTES.md` and `docs/reports/`. Git trailers and the author field do not measure authorship. The record has not been audited commit by commit.

What the author decided, with the place where it is recorded:

| decision | date | where |
|---|---|---|
| the description of the symbols `(H,Y,β)` | 11 Nov 2026 | `docs/reports/guided_statement_review_2026_11_11.md` |
| relation (B2) with (4.1) and `Θ₂`; the quotient `ℤᴺ/rowSpan` | 16 Nov 2026 | same file |
| the operational `B_n(H)`, `(C_{(H,Y)})`, `B_n(H)/(C_{(H,Y)})` (R154–R156) | 22 Nov 2026 | `review_packet.md`, `NOTES.md` |
| degree `n = 0` out of scope; `strict` kept as it is | 28 Nov 2026 | `NOTES.md`, `docs/STATUS.md` |
| everything else in the packet: (C) and (V) of the model, the enumerators, the abstract definition, the dictionary and the general bridge, the (4.2) lemmas, `Certificate.sound` and certificate types, the commands and the group from a table, completeness of characters and subgroups, Lemma 5.1, the declarative reading, the other bridge pieces, `Ψ`/`Φ` and `theorem52`, the concrete examples, the `Q_p` formula and the modular statements (R001–R160 and all of appendix A) | 2 Dec 2026 | `review_packet.md` (verdict line of each entry), `docs/reports/guided_statement_review_2026_11_11.md` |

The review of the statements is complete as of 2 Dec 2026: all 160 numbered entries of the review packet and all 14 rows of its appendix A carry a verdict of approval of their **mathematical description** (what each statement or definition says), with the scope, the date and the author's literal answer in each verdict line.
This is not a proof and not a review of the Lean proofs; it does not cover the command elaborator, the data files, the `Q_p` presentation (from an unreviewed AI report) or the modular direction beyond what their statements say, and the Möbius function used in `Phi` (that of `Subgroup G`) is not proved equal to the paper's (the agreement on `[K,H]` was not formalised).

## 6. Things that look odd, and why

* `sorry`, `native_decide` or `axiom` appear only outside the built library: `experiments/R4/RoadmapSkeleton.lean` (a planning skeleton, `sorry` on purpose), `SNFCert/Spike/Experiments/TestListsS4native.lean` (a Phase-0 experiment with `native_decide`, not imported),
  `tests/lean/A6TargetAxiom.lean` (an `axiom` injected on purpose to test that `#snf_cert … target` rejects it), and `SNFCert/Cert/TestTarget.lean` (a negative-test fixture in `SNFCertTests`, not imported by the root).
  Gate 2 of the CI scans the rest of the sources for these tokens.
* `experiments/`, `SNFCert/Spike/`, `tests/` are labelled in their own `README.md`: what they are and whether `lake build` touches them.
* `SNFCert/Data/*.lean` and `SNFCert/BC/Stage*` use `set_option maxHeartbeats 0` because of their size; they are produced by `scripts/`, are never edited by hand, and are not where the ideas are.
* Several older guides in `docs/guide/` and reports in `docs/reports/` are historical and say so at the top; where they disagree with [`docs/STATUS.md`](docs/STATUS.md), the status sheet is right. [`docs/README.md`](docs/README.md) lists which is which; `tasks/` holds the briefs that were given to the AI sessions, and is historical too.

## 7. Access and format (to confirm)

Since 7 Dec 2026 the repository is public, with its full history and the single branch `master`: <https://github.com/JuanCaGC/burnside-snf-lean>. The PDF of the report is ignored by git (`/paper/*.pdf` in `.gitignore`); it is built with `tectonic paper/writeup.tex` or `make -C paper`. The report itself does not record a commit hash; the submission (Brightspace) names the commit.
The course statement asks for a Lean artifact and a 3–10 page write-up; the deadline was moved to 16 Dec 2026 and submission is through Brightspace (course announcement of 7 Dec 2026). Anything else about format is *to be confirmed with the instructor*.
