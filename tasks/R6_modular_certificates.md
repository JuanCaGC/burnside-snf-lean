# Task R6 — certificates for the modular structure of `B_n(𝔽_p^r)` as a `GL_r(𝔽_p)`-module (prototype; exploratory)

Read first: `CLAUDE.md`, `tasks/R0_common.md`, `docs/paper_notes/07_modulo_GL.md` (the student's derivations and tables for Problem 6.1), `docs/paper_notes/02_el_paper.md` §3 and §6.1,
`docs/spec/bc_definition.md`, `scripts/audit_bc_py.py`; in the public Julia repo (clone into `vendor/groups`, READ-ONLY, commit `055d1b5`): `bc/REPORT.md` (section "BC_n(F_p^r) as a GL_r(F_p)-module (Problem 6.1)"),
`bc/gl_action.jl`, `gl_action_p5.jl`, `gl_classify_p3.jl`, `gl_steinberg_check.jl`, `gl_mtx_r3.jl`, their `*_output.txt` and `gl_action*_certificates.txt` (SNF certificates, Python-list format), `gl_module_notes.md`.

## Context and why it matters
The student's advisor recommended **modular representation theory**. The research thread in this repository is "untrusted computation, small trusted check". For `G = 𝔽_p^r` the group `Aut(G) = GL_r(𝔽_p)` acts on `BC_n(G)` (paper, Problem 6.1, open). The Julia code computed the action for small `(p,r,n)`, found for `p = 2` that the top piece is the **Steinberg module** (`r = n = 2,3,4`, dims `2, 8, 64`) and for odd `p` twisted-Steinberg / principal-series constituents, using GAP's MeatAxe and Brauer-character machinery — all trusted-by-the-reader computations. The goal here is to see how much of that can be turned into **independently checkable certificates**.

## Tiers (stop at the time-box; a clean partial result with a precise obstacle report is fine)
**Tier 1 — Python prototype of the objects and certificates** (`scripts/modcert/`, standard library + exact integer / mod-ℓ arithmetic, no floating point):
1. Build `M = B_n(H)` for `H = 𝔽_p^r` as the cokernel of the relation matrix of the symbols (multisets of `n` characters generating `H^∨`, with (O), (B), (V), duplicate rules, exactly as in the spec / `bn_quotient` of the Julia code,
   no normaliser relations since conjugation is trivial in an abelian group), and the action of `GL_r(𝔽_p)` on generators (permutation of multisets by the dual action on `H^∨ ≅ 𝔽_p^r`). Reproduce the Julia/REPORT values: `B_2(𝔽_2^2) ≅ (ℤ/2)^2`, rank/torsion for `p = 3, r = 2, n = 2` (`ℤ^7`), `p = 5` (`ℤ^46`), …
2. **Certificate A (the action is well defined)**: for every generator `g` of `GL_r(𝔽_p)`, an integer matrix `X_g` with `R · P_g = X_g · R` (`R` = relation matrix, `P_g` = permutation matrix of the action): this is exactly "`g` maps the relation lattice into itself". Also the same for `g⁻¹` (or the order of `g`), so the action is by automorphisms.
3. **Certificate B (composition series over 𝔽_ℓ)**: for `ℓ = p` (modular) and `ℓ ≠ p` (ordinary, via ℚ or a large prime), reduce `M ⊗ 𝔽_ℓ` (use the SNF / free quotient), compute a composition series by a MeatAxe-style search of your own, and emit a certificate: a chain of subspaces with explicit bases `B_i` and matrices `X_{g,i}` such that `ρ_g B_i = B_i X_{g,i}` for all generators, and for each factor an **irreducibility certificate** (Norton's criterion: a word/element `a` in the group algebra with 1-dimensional nullspace `⟨v⟩`, a proof that `v` spins to the whole factor, and a vector `w` that spins the whole dual). Write a checker that uses only exact modular linear algebra.
4. **Steinberg characterisation for `p = 2`** (`r = 2,3,4`): certificate that the top piece is irreducible of dimension `|GL_r(𝔽_2)|_2 = 2^{r(r−1)/2}` (irreducibility certificate above) and that its restriction to the upper unitriangular Sylow `U` is the regular module (a vector whose `U`-orbit spans the whole space and `dim = |U|`). State precisely which external fact closes the argument ("the Steinberg module is the unique simple module of dimension `|G|_p`"): READ or PROVED? say which, with a reference you actually read.
5. For `p = 3`, `r = n = 2`, `M ⊗ ℚ` has rank 7: reproduce the Julia claim "twisted-Steinberg ⊕ principal series" with a **character-theoretic certificate** that can be checked by exact arithmetic (traces of the generators' matrices on each submodule vs. the known character table of `GL_2(𝔽_3)`; give the table and its source).

**Tier 2 — Lean checkers (small, exact, in `SNFCert/Modular/`, imported by the root only if `lake build` stays green)**:
* `Certificate A` soundness: a theorem that `R·P = X·R` implies the permutation action descends to a group automorphism of `Coker R` (use `SNFCert.Core`, `Coker`, `rowSpan`).
* `Certificate B` soundness for **submodule chains** over `ZMod ℓ`: invariant subspace given by `B`, `X` with `ρ_g B = B X_g` is a submodule; quotient dimensions add up. Instances: the `p = 2`, `r = 2` module (dimension 2) and the `p = 3` case if small enough, checked by `decide +kernel`.
Use the sparse/list style of `SNFCert/Sparse` if matrices are large. No `sorry`, no `native_decide`, axioms standard.

**Tier 3 (only if time remains)** — Norton's irreducibility criterion as a Lean theorem over a finite field, and its use on a dimension-≤ 8 instance (the Steinberg module of `GL_3(𝔽_2)`). If the proof is out of reach, write the precise statement and the obstacle.

## Literature and orientation (short section in the report)
What does Mathlib have for modular representation theory? (checked by the lead: `RepresentationTheory/{Maschke,Irreducible,Character,Induced,Semisimple}.lean`; **no** Brauer characters, decomposition matrices, Steinberg module, projective covers; `Algebra/BrauerGroup` is the Brauer group of a field, a different thing) — verify and list exact names. Name 3–5 references on the representation theory of `GL_n(𝔽_q)` in defining characteristic and on MeatAxe/Norton (cite only what you read). Propose 2–3 precise research questions about `B_n(𝔽_p^r)` that a modular-representation theorist would find natural (e.g. is `B_n(𝔽_p^r)` projective? its Loewy structure? multiplicities of Steinberg-type constituents as functions of `(p, r, n)`?), each marked CONJECTURE with the evidence you computed.

## Deliverables
`scripts/modcert/*` + tests, `data/modcert/` certificates (text), `docs/reports/R6_modular_certificates.md` (summary first: what was certified, what is still trusted), the Lean modules of Tier 2 if achieved.

## Time-box
≈ 5 h.
