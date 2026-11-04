# Related work: is Smith normal form for abelian-group presentations already done?

Short answer (checked 2026-11-04): **the SNF → cokernel step and a certificate checker already exist in an
unreleased part of the `hex` project (Lean 4)**; nothing connects it to groups such as `BC_n(G)`. Details and
sources below. Everything marked *(verified)* was read in source form on 2026-11-04; the rest is from
abstracts/search results.

## 1. `hex` (Lean FRO) — `github.com/leanprover/hex` and `github.com/kim-em/hex-dev`
* `leanprover/hex` is an **aggregator** ("Verified computational algebra in Lean 4"), created 2026-06-24,
  Apache-2.0, ~46 commits, requires Lean `v4.35.0-rc3` *(verified)*. Source headers: "Copyright (c) 2026 Lean FRO, LLC.
  Authors: Kim Morrison". The commit log shows ~27 commits by an automated `claude` account and ~19 by `kim-em`;
  `hex-dev/PLAN.md` describes a planner/worker agent workflow. So: reputable maintainer, but largely
  AI-agent-written code — the same epistemic situation as this project.
* The **released** set (`v0.10.0`: matrices, row reduction, Bareiss determinants, LLL, Berlekamp–Zassenhaus,
  permutation groups, number fields, …) does **not** include Hermite or Smith normal form *(verified)*.
* The development monorepo `kim-em/hex-dev` (active; last push 2026-11-04; 34 open issues) contains
  `HexHermite`, `HexSmith` (computational, Mathlib-free) and `HexHermiteTheory`, `HexSmithTheory`
  (Mathlib bridge). The repos `leanprover/hex-smith(-theory)` exist but are **empty** (size 0). Pinned snapshot
  inspected: `kim-em/hex-dev@84fc884ad040de96603af11ee93109eeace85614`.
* What `HexSmith`/`HexSmithTheory` provide *(verified)*:
  * `Hex.Matrix.IsSNF A S`: `S.left * S.leftInv = 1`, `S.right * S.rightInv = 1` (**one-sided inverses**,
    the same design decision as ours), `S.left * A * S.right = diagMatrix S.diag n m`, positive diagonal,
    divisibility chain.
  * `Hex.Matrix.SmithWitness` (rank, diag, left, leftInv, right, rightInv, **intermediate = left·A**) and the
    list-based checker `checkSmithList n m rows c : Bool`, with soundness
    `HexSmithTheory.smith_of_check : checkSmithList … = true → IsSNF …`. The `intermediate` matrix lets the
    checker verify two products instead of a triple product — a trick worth copying.
  * `HexSmithTheory.SmithQuotient A r factors :=
    ((Fin m → ℤ) ⧸ span ℤ (range A)) ≃ₗ[ℤ] (Fin (m - r) → ℤ) × ⨁ i : Fin r, ℤ ⧸ span {factors i}` — i.e. exactly
    our Theorem 2 (our `Coker A ≃+ ℤ^freeRank × Π ℤ/|dᵢ|`), plus `smith_of_checkList`, `smith_equiv_of_checkList`.
  * A **`smith` tactic / `smith%` term** that runs the SNF algorithm in meta code (untrusted), builds the
    certificate, and discharges `checkSmithList … = true` with `of_decide_eq_true … rfl` registered through
    `mkAuxLemma` — the same kernel path as `decide +kernel` (`HexMatrixTheory/Literal.lean`).
    It only accepts closed *literal* integer matrices (`!![…]`).
* Hygiene of the closure `HexSmithTheory` (11 libraries, ≈ 49 k lines) at that commit *(verified by grep)*:
  0 × `sorry`, 0 × `native_decide`, 0 × `axiom`, 0 × `unsafe`, 0 × `implemented_by`; `partial` only in tactic
  meta-code (`presentationInput?`, `latticeInput?`); `@[extern]` only in `HexArith` (C FFI such as
  `lean_hex_nat_extended_gcd`, each with a Lean reference body). Project policy: `native_decide` is banned
  (`SPEC/prior-art.md`). **Not verified**: `#print axioms` on the final theorems (needs a build) and
  whether the code builds against our toolchain (their pin: Lean `v4.35.0-rc3`, Mathlib commit `6b7abb3c`).
* Status caveats: `libraries.yml` marks `HexSmith` `done_through: 7` but `HexSmithTheory` `done_through: 4`;
  unreleased ⇒ the API may move; `HexArith` needs a C toolchain for its FFI objects.
* **Trust verdict.** In Lean you do not need to trust an author: you read the *statements* you rely on
  (`IsSNF`, `SmithQuotient`), check `#print axioms`, and pin a commit. On those criteria hex is a sound
  *independent cross-check* and design reference. It is not (yet) a stable dependency, and it does not
  replace the group-to-matrix link, which is the novel part of this project. See `tasks/C3_hex_probe.md`.

## 2. Mathlib (v4.35.0, grep-verified)
* `Submodule.smithNormalForm` / `Module.Basis.SmithNormalForm` (`LinearAlgebra/FreeModule/PID.lean`): existence
  of adapted bases for a submodule of a free module over a PID — **non-computable, no matrix-level statement**.
* `Submodule.quotientEquivPiZMod` (`…/Finite/Quotient.lean`): needs `finrank N = finrank M` (finite quotient), so it
  misses the free part. `Module.equiv_free_prod_directSum`, `AddCommGroup.equiv_free_prod_directSum_zmod`:
  structure theorems, again existential.
* Missing: `U * A * V = D` with `U, V` unimodular as a Mathlib theorem; any computable SNF; cokernel of an
  explicit integer matrix. (This project fills that gap in `SNFCert/Core.lean` and `Torsion.lean`.)

## 3. Other proof assistants
* **Isabelle/HOL, AFP `Smith_Normal_Form`** — J. Divasón & R. Thiemann, *A Formalization of the Smith Normal Form
  in Higher-Order Logic*, J. Autom. Reason. 2022 (≈ 14 k lines, PID setting, uniqueness). It has a
  `Smith_Certified` theory: run an external SNF routine, check `S = PAQ`, shape and invertibility, fall back to a
  verified algorithm. This is the same certificate pattern as ours.
  <https://link.springer.com/article/10.1007/s10817-022-09631-5>,
  <https://isa-afp.org/browser_info/current/AFP/Smith_Normal_Form/Smith_Certified.html>
* **Coq, CoqEAL** — Cano, Cohen, Dénès, Mörtberg, Siles, *Formalized linear algebra over Elementary Divisor Rings
  in Coq*, LMCS 12(2), 2016: verified SNF over Euclidean domains / constructive PIDs by refinement.
  <https://arxiv.org/abs/1601.07472>
* **Lean 4, `NormalForms` / Kannan–Bachem** — Junye Ji, arXiv:2607.22524 (Jul 2026), repo
  `JJYYY-JJY/lean-normal-forms`: verified executable Kannan–Bachem SNF with bit-cost analysis, **square
  nonsingular matrices only** (our matrices are rectangular and singular ⇒ not applicable), no cokernel theorem.
  <https://arxiv.org/abs/2607.22524>
* **Lean 4, certificates from a CAS** — Baanen, Best, Coppola, Dahmen, *Certifying rings of integers in number
  fields* (arXiv:2409.18030): SageMath computes, Lean checks (`decide`/`native_decide` on list data). Same
  "untrusted search, trusted check" architecture; they do not scale and use `native_decide`.
  <https://arxiv.org/abs/2409.18030>

## 4. What remains original here
1. A kernel-checked **cokernel theorem for rectangular, possibly rank-deficient integer matrices** with a
   one-sided-inverse unimodularity certificate (Theorems 1–2; hex has an equivalent unreleased one).
2. The **pipeline Julia/OSCAR → Lean** for `BC_n(G)` certificates (S₃, S₄, C₂×S₃, …).
3. **(in progress)** Defining `BC_n(G)` in Lean from the paper's definition and proving the group computed
   from the *definition* — closing the group-to-matrix gap (`docs/spec/bc_definition.md`, task C2).
4. Sparse/fast certificate checking tuned to these matrices (task C1).
