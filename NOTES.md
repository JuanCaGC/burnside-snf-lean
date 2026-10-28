# NOTES — Lean verification of SNF certificates for BC_n(G)

Course: NYU Courant MATH-GA 2650. Deadlines: progress check Nov 25, final Dec 9, 2026.
All Lean work lives in this folder. `~/Groups` is read-only (nothing there was modified).

## Status: Phase 0 done. Phase 1: statements DRAFTED for review (`SNFCert/Statement.lean`, 6 `sorry` stubs,
## not imported by the root, so `lake build` is unaffected). Proofs NOT started until the statements are approved.

## Setup
- elan 4.2.4; Lean `v4.35.0`, Lake 5.0.0, Mathlib pinned to tag `v4.35.0` (`lakefile.toml`).
- Project name `SNFCert` (created with `lake init SNFCert math`, `lake exe cache get` OK).
- Note: running `lean --version` outside a project made elan download toolchain v4.35.0
  (the `stable` default) automatically; nothing else was installed.

## What is proved / checked so far (`lake build` OK, no `sorry` outside `Experiments/`)
- `SNFCert/Toy.lean`: for A = [[2,4],[6,8]], U = [[1,0],[3,-1]], V = [[1,-2],[0,1]]:
  `U*A*V = diag(2,4)` (`decide +kernel`), `det U = -1`, `det V = 1`, and
  `toyEquiv : (Fin 2 → ℤ) ⧸ rowSpan A ≃+ Π i, ZMod |d i|`. Proof mechanism (this is the
  shape of the Phase 1 proof):
  1. `rowSpan_mul_left`: unimodular P does not change the row span (P⁻¹ via `Matrix.nonsing_inv_mul`).
  2. `rowSpan_mul_right`: `rowSpan (B*Q) = (rowSpan B).map (x ↦ x ᵥ* Q)`.
  3. `vecMulEquiv`: `x ↦ x ᵥ* Q` is a linear automorphism of ℤⁿ when `IsUnit Q.det`.
  4. `Submodule.Quotient.equiv` transports the quotient along it (rowSpan A ↦ rowSpan D).
  5. `rowSpan_diagonal`: rowSpan of a diagonal matrix = `Submodule.pi univ (fun i => span {d i})`.
  6. `Submodule.quotientPi` + `Int.quotientSpanEquivZMod` give `Π i, ZMod |d i|`.
- `SNFCert/Spike/Checks.lean`: the real S_3 (10×7) and S_4 (54×32) certificates satisfy a
  list-based Boolean checker (`U*A*V = D`, `U*Uinv = 1`, `V*Vinv = 1`) by `decide +kernel`;
  axioms: only `propext, Classical.choice, Quot.sound`.
- NOT yet proved: that the Boolean `check` implies the matrix statements (soundness), that D is
  diagonal with a divisibility chain, and the general theorem. These are Phase 1.

## Timings (this machine, includes ~4 s start-up/import; `SNFCert/Spike/Experiments/`)
| check | S_3 (10×7) | S_4 (54×32) |
|---|---|---|
| list checker, `rfl` / `decide` | 5 s / 5 s | FAILS (max recursion; with raised depth: heartbeat timeout) |
| list checker, `decide +kernel` | 10 s | 44 s |
| list checker, `native_decide` | – | 18 s (adds axiom `…native_decide.ax`: trusts compiler + evaluator) |
| Mathlib `Matrix` equality, `decide +kernel` | 4 s | 34 s |
| `Matrix.det` (7×7 V of S_3), `decide +kernel` | FAILS (kernel deep recursion, 39 s) | – |

## Design findings
- `Matrix.det` is a Leibniz sum: cannot be evaluated even at 7×7. So unimodularity must be
  certified differently: the exporter adds integer inverses `Uinv`, `Vinv` (computed by
  `scripts/export_snf.py` with exact Fractions — an UNTRUSTED helper) and Lean checks
  `U * Uinv = 1`; Mathlib `Matrix.isUnit_det_of_right_inverse` then gives `IsUnit U.det`.
- Orientation: group = ℤⁿ / rowspan(A) with rowspan(A) = `range (x ↦ x ᵥ* A)` (rows of A are
  the relations). `U*A*V = D` acts as: V on the generators (right mult.), U on relations.

## Trust / gaps (to repeat in the write-up)
- Trusted: Lean kernel, Mathlib, the statement of the theorem and of `check`.
- NOT checked by Lean: that the matrix A equals the relation matrix of the paper's Theorem 5.2
  (arXiv:2112.12801). The SNF certificate only says "this A has cokernel …".
- `export_snf.py` and the Julia run are untrusted: only the Lean-checked equations matter.

## AI-assisted parts (course requirement)
- Phase 0 (all of the above: setup, Mathlib search, Toy.lean, exporter, spike files) was written
  by Claude (Sonnet 5.5) under the author's specification; to be reviewed/understood by the author
  before it is cited as their work.

## Phase 1 draft statements (`SNFCert/Statement.lean`) — all STUBS (`sorry`)
- `coker_equiv_pi_zmod`: `U*A*V = D`, `IsUnit U.det`, `IsUnit V.det`, `D` diagonal
  ⟹ `Coker A ≃+ Π j : Fin n, ZMod |d_j|` (`d_j` = diagonal padded with 0; `ZMod 0 = ℤ`).
  The divisibility chain is NOT needed here.
- `coker_equiv_free_prod_torsion`: same hypotheses ⟹ `Coker A ≃+ (Fin freeRank → ℤ) × Π (|dᵢ|>1), ZMod |dᵢ|`.
- `freeRank_eq_sub_rank` (optional): `freeRank = n - A.rank`.
- `Certificate` (A,U,V,D,Uinv,Vinv), `Certificate.check : Bool`, `Certificate.sound`.
- `S3_group`, `S4_group`: concrete results, conditional on `A` being the paper's matrix.
- Sanity (scratch, `decide +kernel`, ~2 min total): `S3cert.check = true`, `S4cert.check = true`,
  free rank 0 and torsion `[2]` resp. `[2,2,2]` — so the hypotheses are satisfiable on real data.
- Technical: `IsDiagRect` is stated as `i = j ∨ D i j = 0` on plain functions because instance search
  fails on the `Matrix` wrapper; a second instance bridges `Matrix`.
