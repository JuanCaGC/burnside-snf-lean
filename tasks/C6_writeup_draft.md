# Task C6 (optional) — first draft of the write-up (LaTeX, 3–10 pages)

This is a *draft the student will rewrite in their own words*; the course asks for understanding, so write it
as a clear skeleton with correct content, not as finished prose to be submitted. Mark every unfinished or
uncertain place with `\todo{…}`.

Read first: `CLAUDE.md`, `NOTES.md`, `docs/related_work.md`, `docs/spec/bc_definition.md`, `SNFCert/Core.lean`,
`SNFCert/Torsion.lean`, `SNFCert/Checker.lean`, `SNFCert/Instances*.lean`, `docs/PLAN.md`.

## Deliverable
`paper/writeup.tex` (+ `paper/Makefile`; compile with `latexmk` if a TeX distribution is available, otherwise just
make sure the source is clean) with sections:
1. Introduction and the problem (the group `BC_n(G)`, why SNF certificates, what "Julia searches, Lean certifies" means).
2. What is proved: Theorem 1/2 in mathematical notation with the proof ideas (row-span lemmas, quotient along a
   unimodular change of basis, diagonal case, reindexing), and the checker with its soundness theorem.
3. The real certificates: S₃, S₄, C₂×S₃ (sizes, timings, how the data enter Lean).
4. **Trust and gaps** — the most important section: trusted base (kernel, Mathlib, the statements, `toMat`, exporter
   output), what is *not* checked (that `A` is the relation matrix of the paper), the incident where a wrong
   generator gave `BC_2(S_6)` instead of `BC_2(C₂×S₃)` and only the Julia-side assertion caught it.
5. Related work (from `docs/related_work.md`, including `hex`).
6. Conclusions and future work.
Leave placeholders for results of tasks C1 (speed), C2 (definition of `BC_n(G)` in Lean), C3 (hex), C5 (audit)
if their reports are not yet in `docs/reports/`; otherwise summarise them.

## Acceptance
Every mathematical claim has a pointer to the Lean declaration (`\texttt{SNFCert.cokerEquivFreeTorsion}` etc.);
no claim that is not true of the repository at the time you write; an "AI assistance" paragraph. ≈ 1 h.
