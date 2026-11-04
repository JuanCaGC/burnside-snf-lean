# Task R5 — mathematics: formulas, bounds and open problems suggested by the paper (pen-and-paper level, evidence by computation)

Read first: `CLAUDE.md`, `tasks/R0_common.md`, `docs/paper_notes/02_el_paper.md`, `03_ejemplos_y_resultados.md`, `05_ejercicios_y_preguntas.md`, `06_questions_for_authors_EN.md`, `07_modulo_GL.md`, `bc_note.tex`,
`docs/spec/bc_definition.md`; public Julia repo (`bc/REPORT.md`, `bc/validation_output.txt`) for computed values; `scripts/audit_bc_py.py` for small-group experiments (|G| ≤ 24).

## Goal
Use the structure of Theorem 5.2 (`BC_n(G) ≅ ⊕_{[H,Y]} B_n(H)/(C_{(H,Y)})`) to **prove, or at least rigorously reduce, patterns that the computations suggest**, and to sharpen the open questions. Output is mathematical text with full arguments where you have them.

## Candidate problems (choose by tractability; explain your choice)
1. **`B_2(H)` for cyclic `H = ℤ/m`**: determine free rank and torsion in closed form (the student's notes record data for `C₃`, `C₄`, `C₇`, dihedral groups); then `B_2(H)/(C)` for the normaliser actions `H^∨ ⋊ Aut` that occur for `D_p` (`H = C_p`, `Y = H`, action `b ↦ −b`) and for `S_n` (`H = C_p`, `C_p ⋊ C_{p−1}`). Aim: a proof of the observed formula for `BC_2(D_p)` (the paper only observes it).
2. **Vanishing bounds**: Proposition 4.1 gives `BC_n(G) = 0` for `n ≥ ℓ + a − 1`. Try to improve it (e.g. in terms of the minimal number of generators of `H^∨`, or exponent), check against computed `cd(G)`.
3. **Conjecture 4.2**: the notes say the literal reading fails for `C₃`, `S₃`, `C₇`. Work out what the true general statement could be for abelian `G` (where everything reduces to `B_n(G)`), prove what you can, and write the exact counterexamples with the group, `n`, and the value `BC_n`.
4. **Problem 6.1 (GL_r(𝔽_p)-module structure of `B_n(𝔽_p^r)`)**: read `07_modulo_GL.md` and the corresponding sections of `bc/REPORT.md`; state what is known/computed, identify the smallest open case, and propose a precise conjecture with the evidence that exists (do not recompute heavy things; small `p` brute force in Python is fine).
5. **Anything else** you find that is both interesting and checkable (e.g. relation to Burnside rings, to birational invariants of the examples in §6.5 `C₂×S₃`).

## Rules specific to this task
Distinguish carefully PROVED (complete argument in the report), COMPUTED, CONJECTURE. If you cite a result from the literature, give the reference you actually read. Verify every formula you claim against computed values (state which). No Lean required, but if a small
statement is easy to check by `decide` against the model, you may add it as a test in `experiments/R5/`.

## Deliverables
`docs/reports/R5_open_problems.md` (summary of results first), optional `experiments/R5/` scripts, and a short "questions for the authors" update (extending `docs/paper_notes/06_questions_for_authors_EN.md` content) at the end of the report.

## Time-box
≈ 4 h.
