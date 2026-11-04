# Report C6 — first draft of the write-up (`paper/writeup.tex`)

Branch `claude/jolly-davinci-6qneqx`. Written by Claude (AI-assisted). Brief: `tasks/C6_writeup_draft.md`.
The draft is a **skeleton for the student to rewrite in their own words**; nothing in it is final prose.

## Result
* `paper/writeup.tex` + `paper/Makefile`. `make -C paper` runs `latexmk -pdf`. Compiled here with TeX Live (installed in the cloud
  container with `apt-get install texlive-latex-base texlive-latex-recommended texlive-fonts-recommended texlive-latex-extra
  texlive-science latexmk lmodern`; needs nothing beyond standard packages: `amsmath, amsthm, booktabs, enumitem, seqsplit, url,
  hyperref, microtype, lmodern, xcolor`). **10 pages** (A4, 11 pt), no undefined references, one harmless overfull box (7 pt),
  two underfull table boxes. The PDF is not committed (`/paper/*.pdf` is in `.gitignore`).
* **The page budget is exhausted** (limit 10; page 10 is ≈ 85 % full). The student should cut, not add, when rewriting; the
  sections that can lose material first are §3 (timing detail), §5.4 (the (N1)–(N11) list can be compressed into a table) and §6.
* 17 `\todo{...}` marks (red, in the text). The ones that matter most: restating the definition of `BC_n(G)` against the paper
  (§1), the paper-vs-spec reading (§5.3), the AI-assistance paragraph in the student's voice (§7), re-measuring timings and running
  `lake build` on the final commit, adding the log of the `theta_check.jl` run (§4.2), verifying the bibliography.
* `scripts/check_tex_names.py` (new, untrusted helper, no Lean needed): checks that each of the 88 `\lean{SNFCert.…}` names cited in
  the text resolves to a declaration (tracks `namespace`/`section`/`end`) or a module. Result on this tree: 88 cited, 0 unresolved.
  Re-run it after rewriting: `python3 -I scripts/check_tex_names.py`. It does not check statements, only that the names exist.

## Structure (mirrors the brief; two sections added)
1 Introduction (definition of `BC_n(G)`, why SNF, "Julia searches, Lean certifies") · 2 What is proved (Theorems 1–2 with the five-step
proof and the index-bookkeeping proof, dense checker, sparse checker, negative tests) · 3 Real certificates (table of 8, how data
enter Lean, what made C1 fast) · **4 Closing the gap: `BC_n(G)` in Lean (C2/C7)** · **5 Trust and gaps** (Layer 1 cokernel/certificate;
the `BC_2(S_6)`-instead-of-`C₂×S₃` incident; Layer 2 definition; list N1–N11 of what is not proved) · 6 Related work (incl. `hex`, from
`docs/related_work.md` and C3) · 7 Conclusions, future work, AI assistance, reproducibility.

## How the claims were checked
* Every Lean statement quoted was read in the source (`Core.lean`, `Torsion.lean`, `Checker.lean`, `Instances*.lean`,
  `Sparse/*.lean`, `Presentation.lean`, `BC/{Group,Char,Model,Tests,BC2S3,BC2S4,BC2C2S3,RowAgree,Stage}.lean`, `Axioms.lean`,
  `NegativeTests.lean`), not copied from the reports. Theorem 1/2 proof steps and lemma names are from the code.
* Numbers (matrix sizes, groups, timings, counts of configurations) are copied from the reports and the Lean statements; the source is
  named next to each in the text. Timings are *not* re-measured.
* Re-run here: the hygiene grep (`sorry|native_decide|axiom|unsafe|implemented_by|partial|opaque|@[extern]|ofReduceBool|run_cmd|
  macro|elab|syntax`) over all modules reachable from `SNFCert.lean` — only two docstring mentions (`Sparse/Defs.lean:8`,
  `Instances.lean:116`).
* **Not done:** no `lake build`, no `#print axioms` run (the axiom claims repeat `SNFCert/Axioms.lean` and the reports); no Julia
  (so `theta_check.jl` results are quoted from `NOTES.md` only; there is no log in the repository); the paper arXiv:2112.12801 was not
  read (no access), so the definition in §1 is the spec's transcription, flagged as such; the bibliography entries other than the
  arXiv numbers given in the repository are from memory/the repository's `related_work.md` and flagged `\todo`.

## Inconsistencies found in the repository's own documents (not edited: outside this task's files)
1. `NOTES.md` line 9 ("Not done: … definition of BC_n(G) in Lean") is stale: C2/C7 define it and prove `BC2_S3`, `BC2_C2S3`, `BC2_S4`.
2. `docs/reports/C8_bc_audit.md` §6 item 8 and F5 say only `BC₂(S₃)` is proved in Lean; true at the time, now superseded by C7 (merged).
3. `docs/reports/C2_bc_model.md` marks Step E "not done — blocked"; superseded by C7.
4. `docs/related_work.md` §4 item 3 says "(in progress)"; and §1 says 0 × `implemented_by`, corrected by C3 (2, in `HexBasic/Kernel.lean`);
   the draft uses the corrected statement.
5. `Model.lean:70` docstring still says `H != [1]` where the code is `H != [T.one]` (C8 finding F4; the draft does not mention it).
6. `NOTES.md` has two slightly different accounts of the wrong-generator incident (split transpositions → `591×259`, group of `S₆`; vs.
   "actually computed `BC_2(S_6)`"); they are consistent, and the draft combines them using the `S6_sparse_group` data as evidence.
7. `CLAUDE.md`/`AGENTS.md` quote "≈ 2 min / 34 s / 57 s" build/check times (author's Mac); the cloud container is 2–5× slower
   (C5 §6, C1 §2). The draft quotes the sources and says which machine.

## Decisions I made that the student may want to reverse
* Presented the definition of `BC_n(G)` in the introduction (the brief asks for "the group `BC_n(G)`") in the spec's form, with all
  uncertain readings (V by positions, sign of `Θ₂`) named in a `\todo` rather than resolved.
* Gave §5 (trust) two layers as the brief asks and added an explicit "what the evidence is not" paragraph (three implementations read
  the same textual spec).
* Put the AI-assistance paragraph in the third person with a `\todo` for the student's first-person statement; I did not claim the
  student reviewed anything beyond what `NOTES.md` records (Phase 1 statements and decisions; later `REVIEW:` definitions are
  "to be reviewed").
* Did not cite the C9 brief as done: it is listed as future work "not done at the time of writing".

## Time
≈ 1.5 h wall-clock including installing TeX Live (≈ 3 min) and fitting the page limit.
