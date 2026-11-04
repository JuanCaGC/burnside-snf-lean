# Task R3 — computational exploration beyond the paper's tables

Read first: `CLAUDE.md`, `tasks/R0_common.md`, `docs/paper_notes/00_LEEME.md`, `02_el_paper.md` (§4–§6), `03_ejemplos_y_resultados.md`,
`05_ejercicios_y_preguntas.md`, `06_questions_for_authors_EN.md`, `docs/spec/bc_definition.md`, `scripts/audit_bc_py.py` (a brute-force direct-definition reference that handles |G| ≤ 24).
Public data: `bc/REPORT.md`, `bc/validation_output.txt` in the Julia repo (values the Julia code computed and compared with the paper).

## Goal
Find out what more can be learned by computing `BC_n(G)` for many more groups, and test the paper's conjectures. Python only (no Julia/GAP in the cloud; `sympy` and
`numpy` via pip are fine, but write exact integer linear algebra yourself or with `sympy`/`fractions`; no floating point for group structure).

## Steps
1. **A faster reference**: implement Theorem 5.2 (decomposition over conjugacy classes `[H,Y]` of pairs, `B_n(H)/(C_{(H,Y)})`) in `scripts/bc52.py`, so that groups of order up to ≈ 100 are
   feasible, **validated** against (a) `audit_bc_py.py` (direct definition) on all groups where both run and (b) the values in `bc/REPORT.md` / `validation_output.txt`. Groups come from permutation
   generators (write a small Schreier–Sims-free closure; orders ≤ 200 are fine).
2. **Data**: compute `BC_n(G)` for `n = 2, 3, 4` for as many groups as you can reach: cyclic, abelian (all types up to order ≈ 64), dihedral, dicyclic/quaternion, `S_n` (n ≤ 6), `A_n`, `AGL(1,p)`,
   direct and semidirect products, Frobenius groups, extraspecial groups of order 27 and 32, ... Save as CSV in `data/bc_table.csv` (group, order, n, free rank, torsion invariants, #[H,Y], time).
3. **Test conjectures** with the data: (a) Conjecture 4.2 of the paper (`cd(G) ≤ log₂|H|` for a maximal abelian `H`, and the `ℚ`-version) — the student's notes record that the literal reading
   fails for `C₃`, `S₃`, `C₇`: find all small counterexamples, try to guess the intended statement; (b) the dihedral formula observed for `BC_2(D_p)`; (c) the bound
   `BC_n(G) = 0` for `n ≥ ℓ + a − 1` of Proposition 4.1 — how sharp is it? compute `cd(G)` exactly for all groups reached; (d) behaviour of free rank vs torsion, for abelian `G` find the closed form of
   rank and torsion in terms of the type of `G`; (e) anything surprising.
4. **Cross-checks with the Lean/definition layer**: for ≥ 5 new groups of order ≤ 24 compare `bc52.py` with the direct-definition code (`audit_bc_py.py`) — each agreement is evidence for Theorem 5.2 ⇔ definition.
5. **Write down** conjectures with evidence tables and what would be needed for a proof. Separate COMPUTED from CONJECTURE.

## Deliverables
`scripts/bc52.py` (+ tests), `data/bc_table.csv`, `docs/reports/R3_explore.md` (summary first; tables; conjectures; limits of the computation).

## Time-box
≈ 4 h.
