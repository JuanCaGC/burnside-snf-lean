# SNFCert — Lean 4 verification of Smith normal form certificates for combinatorial Burnside groups

Course project (NYU Courant, MATH-GA 2650) by Juan Camilo González C.

Lean 4 + Mathlib. For an integer matrix `A` with `U * A * V = D` (`U`, `V` unimodular, `D` diagonal) the project proves
`ℤⁿ / rowspan A ≅ ℤ^(n−r) × ⨁ ℤ/dᵢ`, a computable certificate checker with its soundness proof, and applies it to
certificates produced by a Julia/OSCAR implementation of the combinatorial Burnside groups `BC_n(G)` of
Tschinkel–Yang–Zhang (arXiv:2112.12801): `BC₂(S₃) = ℤ/2`, `BC₂(S₄) = (ℤ/2)³`, `BC₂(C₂×S₃) = (ℤ/2)⁵ × ℤ/4`.

**What is not proved here:** that the matrix `A` is the relation matrix of `BC_n(G)` as defined in the paper.
See `NOTES.md` (decisions, trust base), `docs/PLAN.md` (plan, in Spanish), `docs/related_work.md`,
`docs/spec/bc_definition.md` and `docs/reports/`.

```
lake exe cache get && lake build      # ≈ 2-4 min; Lean v4.35.0, Mathlib v4.35.0
```
