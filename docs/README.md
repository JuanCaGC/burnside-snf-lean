# docs/ — a map of the documentation

This repository grew in about five weeks (4 Nov – 2 Dec 2026) through many short working sessions, most of them with an AI assistant. It therefore holds
two kinds of text: a few **current** documents that say what is true now, and a large amount of **historical** material (plans, task reports, audits, study
guides) that was true on the day it was written and was kept as a record. This page tells you which is which. Written on 2 Dec 2026.

**One rule settles every conflict: [`STATUS.md`](STATUS.md) is right.** If any other document disagrees with it, the other document is out of date.

## 1. Where to start

| you want to… | read |
|---|---|
| judge the project in a few minutes: what is claimed, how to check it, what is not proved | [`../REVIEWING.md`](../REVIEWING.md) |
| know exactly what is proved, what is only computed, and what is open | [`STATUS.md`](STATUS.md) |
| know what you must trust (kernel, Mathlib, the statements, the data files) | [`../TRUST.md`](../TRUST.md) |
| read the mathematical definition that the Lean code formalises | [`spec/bc_definition.md`](spec/bc_definition.md), then the `REVIEW:` docstrings in `SNFCert/BC/Model.lean` and `SNFCert/Roadmap/Thm52*.lean` |
| see which statement was reviewed by the author, with date and scope | [`guide/research/review_packet.md`](guide/research/review_packet.md) (160 entries and an appendix) and [`reports/guided_statement_review_2026_11_11.md`](reports/guided_statement_review_2026_11_11.md) |
| read the report | [`../paper/writeup.tex`](../paper/writeup.tex) (the PDF is built with `make -C paper`; it is not versioned) |
| understand the library layout | [`guide/library/README.md`](guide/library/README.md) |
| find the decision log | [`../NOTES.md`](../NOTES.md) |

## 2. The labels used here

* **Current** — kept in step with the code; checked on 2 Dec 2026.
* **Reference** — describes a stable part (a format, a definition, a layout); read it with the current documents next to it.
* **Study guide** — written for the author to learn and defend the code; may cite old branches and `file:line` positions that have moved.
* **Historical** — a snapshot of one day, never rewritten. It often says "not proved" about things proved later, or quotes old counts (for example the number
  of CI gates). Read it as a record of what was done and why, not as a statement of what is true.
* **Evidence** — raw outputs (logs, tables, hashes) that back a report.

## 3. Map of `docs/`

| path | language | label | what it is |
|---|---|---|---|
| [`STATUS.md`](STATUS.md) | English | **current** | the canonical status sheet: object and convention, what is proved, what is computed, what is open, approvals with dates |
| [`spec/bc_definition.md`](spec/bc_definition.md) | English | reference | the definition of `BC_n(G)` and of the model, as specified before it was formalised. Its header still says "draft" (written 4–5 Nov); the reviewed Lean statements are in the review packet |
| [`spec/formats.md`](spec/formats.md) | Spanish | reference | proposal for the certificate and group file formats; the parsers in `SNFCert/Cert/` are the authority |
| [`guide/library/`](guide/library/README.md) | English / Spanish | reference | how the package is split into Lake libraries; a tutorial on the commands |
| [`guide/research/review_packet.md`](guide/research/review_packet.md) | Spanish | **current** | one entry per `REVIEW:` statement (R001–R160) plus appendix A, each with its verdict line |
| [`guide/lean/`](guide/lean/README.md) | Spanish | study guide | walk through the Lean files, with defence questions. `trust_map.md` is marked historical |
| [`guide/pipeline/`](guide/pipeline/README.md) | Spanish | study guide | Julia → certificate → Lean: every script, data file and generated file. The banner at the top of each file says what is outdated |
| [`guide/research/`](guide/research/README.md) | Spanish | study guide | the mathematics, the results table, open questions, a glossary. `results_table.md` is marked historical. The `.tex` files are AI drafts of sections of an Overleaf note, superseded by `paper/writeup.tex`; `verify_certs.py` re-checks `certs/*.txt` without Lean; the `.g` files are GAP scripts for the modular computations |
| [`design/`](design/) | Spanish | historical | the 5 Nov design of the library, a map of the project of that day (`project_map.md`) and the plan of next steps. `decisions.md` is the log of the library decisions D-L1…D-L8 (provisional as of 5 Nov) |
| [`paper_notes/`](paper_notes/README.md) | Spanish (one English file) | study guide | the author's own notes on the paper, with provenance labels; links to the Julia code point to the pinned commit of the public Julia repository |
| [`related_work.md`](related_work.md) | English | reference | is Smith normal form for group presentations already done? Checked on 4 Nov 2026; mentions the unreleased `hex` libraries |
| [`patches/julia/`](patches/julia/README.md) | English | historical | six diffs proposed against the Julia repository (`055d1b5`). They were not applied by this repository |
| [`reports/`](reports/README.md) | mixed | historical + evidence | about 60 reports (one per task or audit) at the top level and their data folders, about 250 files in all. See below |

### The reports in `docs/reports/`

Every report was written by an AI session (Claude, or GPT/Codex for the cross-audits) unless it says otherwise, and describes the repository on the day it
was written. Its file name starts with the task identifier:

| prefix | meaning |
|---|---|
| `C*` | the first batch of cloud tasks: fast checker (C1), model of `BC_n(G)` (C2), the `hex` probe (C3), audits (C5, C8, C10), the first write-up draft (C6), foundations (C9) |
| `R*` | research and performance: Lean performance (R1), review of the Julia code (R2), computational exploration (R3), formalisation roadmap (R4), open problems (R5), modular certificates (R6, R8), Theorem 5.2 in Lean (R7), `BC₂(A₅)` (R9) |
| `L*`, `F*`, `A*` | the commands `#snf_cert`, `#bc_cert`, `#bc_auto`, the library packaging, and their fixes |
| `B*` | the bridge between the executable model and the abstract definition (B1–B6c) and the cross results (B7) |
| `D*`, `Dp_certs` | documentation tasks; the certificates of the presentation `Q_p` for nine primes |
| `GPT_*`, `referee_*`, `review_*`, `audit_*`, `codex_audit_*` | audits and cross-reviews by a second model |
| `research_theory_*` | pen-and-paper theory reports; **not** verified in Lean |
| `lemma51_plan`, `guided_*`, `numerical_analysis_*`, `public_repo_proposal`, `docs_*` | plans and records of the later sessions (Lemma 5.1, the guided review of the statements, numerical analysis, documentation) |
| `*_data/`, `*_evidence/` | evidence: logs, tables and hashes cited by the report with the same prefix |

Names such as `claude/b6c-assembly-…` in the reports are branch names of the working sessions.

## 4. Outside `docs/`

| path | what it is |
|---|---|
| `SNFCert/` | the Lean library (see [`../README.md`](../README.md) for the layers). `SNFCert/Data/` and `SNFCert/BC/Stage*` are **generated** by `scripts/` and never edited by hand |
| `certs/` | certificates (`U·A·V = D` blocks) and group tables produced by Julia/OSCAR or Python; `certs/oracle/` holds symbol lists of the direct definition computed by Julia |
| `data/` | group tables read by the Lean commands (`data/crossmore/`), numerical tables, and the inputs of the modular certificates (`data/modcert/`) |
| `scripts/` | exporters (certificate → Lean data file), generators, audits, and the gate script `scripts/ci.sh` (15 gates) |
| `tests/` | negative tests and golden inputs. They exist to be *rejected*; see [`../tests/README.md`](../tests/README.md) |
| `demo/` | five short Lean demos, three of which end with an error on purpose to show a rejected certificate; run with `bash demo/run_all.sh` |
| `experiments/` | scratch material that `lake build` does not touch (except `downstream/`, used by two gates); see [`../experiments/README.md`](../experiments/README.md) |
| `ci/` | a GitHub Actions template and `AxiomsExtra.lean`, extra axiom checks run by the axioms gate (outside `lake build`) |
| `paper/` | the report `writeup.tex` (final version, 9 pages) and `julia_note_v2.tex` (an updated version of a separate note on the Julia computations, kept for the author) |
| `tasks/` | the briefs that were given to the AI sessions, kept as a record; see [`../tasks/README.md`](../tasks/README.md) |
| `AGENTS.md`, `CLAUDE.md` | instructions for AI coding agents working in this repository (the project rules: no `sorry`, no new axioms, never edit generated data) |

## 5. About the language

The report, `README.md`, `REVIEWING.md`, `TRUST.md` and `STATUS.md` are in English. Most of the guides and reports written for the author are in Spanish,
because the author's working language is Spanish; identifiers and code inside them are in English. A Spanish file is not less reliable than an English
one: use the labels above, not the language, to decide how much weight to give it.

## 6. Removed from the tree

On 2 Dec 2026 the author's personal study material was removed from the working tree: `docs/PLAN.md` (the course plan of 4 Nov), `docs/guide/research/defensa_preguntas.md`,
`docs/guide/lean/defense_questions.md`, `docs/guide/research/progress_check_outline.md` and `docs/paper_notes/05_ejercicios_y_preguntas.md`. They remain in the git history
(for example `git show de48992:docs/PLAN.md`); some historical reports still mention them by name.

## 7. What was and was not checked in this tidy-up

Checked on 2 Dec 2026: every relative link in the Markdown files resolves (apart from two false positives in mathematical text). The 14 gates that `scripts/ci.sh` had then (it has 15 now, with the certificate audit) passed on `a6182d0`, whose Lean sources are those of the current tree except for this tidy-up (documentation only; the gates are re-run at the end). Not checked: that every historical report is free of typos or old numbers, because they are
not meant to be corrected.
