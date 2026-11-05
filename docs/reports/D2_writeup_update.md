# D2 — update of the write-up, the progress-check guide and the defence questions (branch `claude/d2-writeup-50955e`)

Documentation only. Written by Claude (AI-assisted). Base: `master` `9d5124f` (2026-11-05). Labels: **MEASURED** = I ran it; **READ** = from a report/source; **NOT DONE** = say so.
**I did not run Lean, `lake build` or LaTeX** (the brief forbids Lean processes; no TeX distribution is installed: `which latexmk pdflatex` is empty). Names of Lean declarations were checked by grep only.

## 1. What changed
| file | change |
|---|---|
| `paper/writeup.tex` | abstract, roadmap, new §"The commands" (`#snf_cert` / `target` / `strict`, `#bc_cert`, `#bc_auto`, with a guarantees table), `BC2_A5` and the R9 staging paragraph, C9 results (normalisation, declarative form, side condition) in §model, new §"The abstract theory" (R7 Theorem 5.2, B1, B3, B2, modular side direction), new §"Audits" (C5, C8, C10, GPT/Codex), the (N1)–(N12) list of what is not proved rewritten (adds: B4 not merged, 26×11 vs 24×11 vs 10×7, table vs named group, n = 0, A5 via row *set*), summary / future work / AI paragraph / reproducibility. 24 `\todo`. ≈600 lines: **longer than 10 pages is likely; the student must cut** |
| `paper/Makefile` | `make check` (no TeX needed) and `all` falls back to the checks when `latexmk` is missing |
| `scripts/check_tex_syntax.py` (new) | braces, `\begin/\end`, `\ref`/`\cite`, odd `$` per paragraph, non-ASCII report |
| `scripts/check_tex_names.py` | now understands `theorem _root_.A.B` (two false positives removed) |
| `docs/guide/research/results_table.md` | new rows RT-A10–A12 (L6, strict, A2), RT-C16 (BC2_A5), RT-C17 (F4), RT-G11 (R8), RT-H7 (GPT audit), new section I (RT-I1–I6: R7, B1, B3, B2, what is not done), corrected RT-C9/E7/H6, V16 |
| `docs/guide/research/progress_check_outline.md` | slides rebuilt to 9 + 1 optional + reserve (≈9:15–9:45), §1.1/§1.2 updated, §2.1 limits text updated, §3 demo with the commands that exist now |
| `docs/guide/research/open_questions.md` | "Actualización D2" block (OQ-A3, A6, A7, B9, §C; new OQ-A9 n = 0, OQ-A10 which matrix) |
| `docs/guide/research/defensa_preguntas.md` (new) | the 15 questions, Spanish, one page |
| `docs/guide/research/README.md` | index line |

## 2. Verification I did (MEASURED)
* `python3 -I scripts/check_tex_names.py paper/writeup.tex`: **151 cited `SNFCert` names, 0 unresolved** (grep-level; it does not elaborate Lean). Names with Greek letters (`φ_inj`, `φeq`) are typed with `\ensuremath{\varphi}` and are not covered by the checker; I checked them with a separate grep (`SNFCert/Roadmap/BridgeS3.lean:209,347,350`).
* `python3 -I scripts/check_tex_syntax.py`: braces, environments, refs, cites, `$` parity: OK. Not a compilation. **The `.tex` has never been compiled by anyone since the C6 skeleton (C6 also had no TeX).** Risks I know of: `\lean{…}` inside `\overset`/math (I removed those), `\seqsplit` in table cells, over-wide table `tab:cmds` (four `p{}` columns summing to 14.4 cm: text width is ≈ 15.9 cm).
* The commands in the demo come from existing files (`SNFCert/Cert/TestTarget.lean`, `SNFCert/Lib/TestBCCmd.lean`) and their pinned `info:` messages; **not run**.

## 3. Statements in the drafts that depend on something unmerged or unverified
1. **B4** (completeness of `T.subgroups`; session `b4-subgroups`, *working*): `mem_subgroups_iff` does **not** exist on master 9d5124f. Dependent text: `writeup.tex` (N3) and its `\todo`; `results_table.md` RT-C9 (edited), RT-I5, OQ-A6 note; outline slides 7 and 9, §1.1 bullet; `defensa_preguntas.md` P8, P12. If B4 lands, edit all of these.
2. **A5** (table "what each command guarantees" in `TRUST.md`; session `a5-format-edge`, *working*): `writeup.tex` §commands uses TRUST §3b–3c and carries a `\todo` to replace it. **A4** (downstream consumer): not mentioned.
3. **"Build green" for everything in the lists** is second-hand: each report says its own files built with standard axioms; no session has built the merged tree end to end except as reported in the PRs (B1, B2: `scripts/ci.sh` all gates passed). R9 states it did *not* complete a full `lake build` and did not elaborate `SNFCert/Axioms.lean` after its last edit (a grep shows a `BC2_A5` line there; I did not check that it is standard). `BC2_A5` is claimed PROVED-Lean on R9's word.
4. **GPT audit**: I read its 10-line summary and §§2, 3, 6; the other sections (≈190 lines of attack logs) only skimmed. Its content is quoted as *its* READ/MEASURED claims. The claim "the model matches the paper for n ≥ 1" is the auditor's, not mine.
5. **Timings** in `writeup.tex` and the guide are copied with their source label (C1, C7, R9, F4, L6, A2); all are single runs, on loaded or cloud machines; none re-measured.
6. **R7's finding** that the paper's case analysis for Ψ omits two cases is R7's (AI) claim; flagged in the text for the student to check against the paper.
7. The "who wrote what" statement in the AI paragraph is taken from `NOTES.md`/the task list; whether Julia's `BurnsideC.jl` was AI-assisted is a `\todo` for the student.

## 4. What I could not verify / did not do
* LaTeX compilation; page count; the layout of tables.
* Lean builds, `#print axioms`, any timing.
* The reference list (arXiv:2607.22524 and DOI details are carried over from `docs/related_work.md` with the old `\todo`s).
* The paper itself (no network use here); the statement of Theorem 5.2 in `writeup.tex` is R7's.
* I did not shorten the text to 3–10 pages: the course asks the student to cut; the outline §2 has a page budget.

## 5. Name resolver used (reproduce V16)
A 20-line Python script that walks `SNFCert/**/*.lean`, tracks `namespace`/`end`, and maps short names to fully qualified ones; equivalent to `scripts/check_tex_names.py` which is now in the repo. Example: `mem_subgroups_iff -> MISSING`, `BC2_A5 -> SNFCert.BC.BC2_A5 (SNFCert/BC/BC2A5.lean)`.

## 6. CI
**`bash scripts/ci.sh` was NOT completed.** The worktree has no `.lake/build`, so its first gate (`lake build`) started a cold build of the whole project (not cheap, and the brief forbids Lean processes); I stopped it after about two minutes and killed the stray `lean` processes of this worktree. Nothing in Lean, `lakefile.toml` or `SNFCert.lean` was changed (`git diff origin/master --stat -- '*.lean' lakefile.toml` is empty), so the build gate cannot be affected; the other gates were not run.
