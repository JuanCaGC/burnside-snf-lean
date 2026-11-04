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
**Update (all of C1, C2, C3, C5, C7, C8 are merged in `master`):** summarise them from their reports in `docs/reports/`
(C1 sparse checker: S₆ in 12 s; C2/C7: `BC_n(G)` defined in Lean and `BC2_S3`, `BC2_C2S3`, `BC2_S4` proved from the definition;
C3 hex probe; C5/C8 audits incl. finding F1 on `Θ₂` and the Julia check `scripts/theta_check.jl`; the related-work file).
Section 4 (trust) must have two layers: (i) the cokernel/certificate layer (kernel + statements + `toMat`); (ii) the definition layer
(`BCModel`, `GroupEnum`, `REVIEW:` definitions: agreement with two independent implementations, but the match with the paper's §4
is the student's reading). Include the list of what is still not proved (end of `docs/reports/C7_bc_step_e.md`, §8 of
`docs/reports/C8_bc_audit.md`) and a short "future work" (Theorem 5.2 vs direct definition in Lean, larger groups, abstract Mathlib definition).

## Acceptance
Every mathematical claim has a pointer to the Lean declaration (`\texttt{SNFCert.cokerEquivFreeTorsion}` etc.);
no claim that is not true of the repository at the time you write; an "AI assistance" paragraph. ≈ 1 h.
