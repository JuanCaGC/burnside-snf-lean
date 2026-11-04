# Task R4 — read the paper critically and plan (and start) the formalisation of Theorem 5.2

Read first: `CLAUDE.md`, `tasks/R0_common.md`, `docs/paper_notes/02_el_paper.md`, `docs/spec/bc_definition.md`, `docs/reports/C9`-style context: `docs/reports/C2_bc_model.md`, `docs/reports/C8_bc_audit.md`;
the Lean sources `SNFCert/BC/Model.lean`, `SNFCert/BC/BC2S3.lean`, `SNFCert/BC/BC2S4.lean`, `SNFCert/BC/BC2C2S3.lean`, `SNFCert/Sparse/*`.

## Goal
(1) A critical reading of the paper's theory (§2 Möbius inversion, §3 symbol groups, §4 definition, §5 Lemma 5.1 and Theorem 5.2 with proofs); (2) a concrete formalisation roadmap for
"**Theorem 5.2 ⇔ the direct definition**" in Lean; (3) the cheap formal results that are already available.

## Steps
1. **Easy formal corollary — do it first.** The repository now proves, with the kernel, for `S₃`, `S₄`, `C₂×S₃`: (i) the group presented by Julia's *Theorem 5.2 matrix* (`Data.*.A`, e.g. `S3_group`,
   `S4_group`, `C2S3_group`, or the sparse versions `Sparse.*_sparse_group`) and (ii) `BCModel 2 E` (`BC2_S3`, `BC2_S4`, `BC2_C2S3`) are isomorphic to the *same* explicit group. State and prove
   `Nonempty (Coker (toMat … Data.S3.A) ≃+ BCModel 2 s3E)` and the two analogues, as a new module that imports only what it needs (use the sparse results, avoid the heavy dense modules). Explain in the report
   in plain words what this does and does not say (an abstract isomorphism of two computed groups; not that Ψ maps one presentation to the other).
2. **Critical reading.** Reconstruct every proof of §2–§5 in your own words in the report; list every gap, ambiguity or erratum (the student's notes already flag: (B) as printed vs. the operational relation in the proof of Lemma 5.1;
   Conjecture 4.2 literal reading). For each, say whether it affects the Lean definition (`SNFCert/BC/Model.lean`) and how.
3. **Roadmap.** For Theorem 5.2 give a decomposition into Lean-sized lemmas with exact Lean statements (skeletons in the report, not in the build): Möbius inversion on a finite poset (paper Lemma 2.1 / Cor. 2.2) and the poset of abelian
   subgroups of `G`; the maps `Ψ`, `Φ` on `SC_n(G)`; descent of `Ψ` to the quotients; Lemma 5.1; the final isomorphism. For each lemma: what Mathlib already has (search the Mathlib in `.lake/packages/mathlib`; report exact names/paths, e.g. incidence algebras / Möbius functions for posets, `Finset` sums over `Icc`), what is missing, estimated size, difficulty, and the dependency graph.
4. **Start formalising the smallest reusable piece** that Mathlib lacks (probably Möbius inversion on a finite partially ordered set in the form the paper uses): a self-contained module `SNFCert/Roadmap/Mobius.lean` with a full proof, imported by the root only if
   `lake build` stays green. If Mathlib already has it, state how to use it and prove the instance needed (subgroup lattice of an abelian group, via `Subgroup`/`AddSubgroup` and its Möbius function `μ(H',H)` as in paper (2.1)).
5. **Concrete verification target**: for `G = S₃`, `n = 2`, describe exactly what `Ψ` does on the 11 symbols (use `certs/oracle/direct_symbols_S3_n2.txt`) and what matrix it produces; compare with the 10×7 matrix of Theorem 5.2.
   Is a kernel-checkable explicit isomorphism (two integer matrices `P`, `Q` with `P·A₁·Q = A₂` up to the SNF normalisation) feasible? Compute it in Python and, if small, check it in Lean.

## Deliverables
`docs/reports/R4_formal_roadmap.md`, the new Lean modules (green build), and (if produced) `scripts/` for the Python computation of `P`, `Q`.

## Time-box
≈ 4 h.
