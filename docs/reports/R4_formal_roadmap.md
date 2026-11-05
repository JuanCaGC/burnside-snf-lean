# R4 — Reading the paper critically, and a formalisation roadmap for Theorem 5.2

Branch `claude/gallant-hopper-1ao6lj`. Written by Claude (AI-assisted; the student must be able to re-run every command below and
explain every claim). Labels used throughout (as in `tasks/R0_common.md`): **PROVED** (Lean build green, or a proof written out in
full), **COMPUTED** (a program I ran says so), **READ** (taken from a source, which is named), **DERIVED** (my own reasoning, not
machine-checked), **CONJECTURE**.

## 0. Summary

1. **PROVED (Lean, kernel, standard axioms only)** — `SNFCert/Roadmap/Thm52Cross.lean`: for `G = S₃, S₄, C₂×S₃`,
   `Nonempty (Coker (SparseMat.toMat … Data.Sparse.*.A) ≃+ BCModel 2 E)`. The group presented by Julia's Theorem 5.2 matrix and the group
   defined from the direct definition are isomorphic *as abstract groups* (both are the same explicit group). This is **not** "Ψ maps one
   presentation to the other" (§1).
2. **PROVED** — `SNFCert/Roadmap/PsiS3.lean` (+ `PresentedIso.lean`): for `S₃, n = 2` an **explicit** isomorphism
   `Coker (10×7 Theorem 5.2 matrix) ≃+ BCModel 2 s3E` whose map on generators is `Ψ` (the identity on the 11 symbols for `S₃`) followed by "send a symbol to its conjugacy-class
   representative". It is certified by six integer matrices (entries in {−1,0,1}) and four equations checked by `decide +kernel` (§4).
3. **PROVED** — `SNFCert/Roadmap/Mobius.lean`: Mathlib already has the Möbius function of a locally finite order and inversion *with a top or a bottom*
   (`IncidenceAlgebra.mu`, `moebius_inversion_top/bot`). It lacks (a) the paper's `Ψ/Φ` inversion on an arbitrary finite poset (𝓗 has no top for `S₃`),
   (b) Weisner's theorem = **paper Lemma 2.1** (also in the interval form the paper actually uses, with an ambient subgroup `H`), (c) "μ only depends on the interval". All proved (`phi_psi`, `psi_phi`, `weisner_inf_le`, `weisner_inf`, `lemma_2_1`, `lemma_2_1'`, `mu_map`).
4. **COMPUTED** — `scripts/r4_psi_check.py`: on the model's *own* presentation (relations (C),(V),(B2) with `Θ₂`), for 17 pairs `(G,n)` (S₃, S₄, C₂×S₃, C₃×C₃, C₂×C₄, D₄, Q₈, A₄, C₂³, … up to `n=3`)
   `Ψ∘Φ = Φ∘Ψ = Id`, `Ψ(R_BC) ⊆ R_BC′`, `Φ(R_BC′) ⊆ R_BC` (as lattices, not just cokernels). This is the *content* of Theorem 5.2, independent of Julia's matrices; negative controls (wrong `Θ₂`) fail as they should (§5).
5. **COMPUTED** — Lemma 2.1 and Corollary 2.2 hold on 11 small abelian groups; the paper's (4.3) ("partial sums vanish") adds nothing to the relation lattice of the model in 25 cases (so the model, which does not impose it, is not weaker than the paper's `BC` in those cases).
6. **Critical reading (§6).** I read the paper itself this time (arXiv v1, all 19 pages; the proxy let `arxiv.org` through). The proofs of §2–§5 are *correct but terse*; I list 16 gaps/errata. Genuine ambiguities: (B) of §3 as printed, the list of identities in the proof of Lemma 5.1 (needs `b ≠ 0`), the reading of (V) (positions — forced by the paper's own §6.5), (4.3) imported from another paper. **None changes `SNFCert/BC/Model.lean`**; two affect how Lemma 5.1 must be formalised. Line by line, `Model.lean` agrees with the printed definition, including the sign of `Θ₂` (§6.3).
7. **Roadmap (§7).** 13 Lean-sized lemmas L0–L12 with exact statements (type-checked skeleton in `experiments/R4/RoadmapSkeleton.lean`, not in the build), Mathlib names, sizes, difficulty, dependency graph. Done: L0, L1, L1′, L2-generic. Remaining ≈ 1 500–2 000 lines; hard core = L3 (dependent-type bookkeeping of symbols), L7/L8 (the `Θ₂` computations).
8. **What the roadmap buys (§7.3).** L0–L9 formalise the paper's key theorem `BC_n(G) ≃ BC′_n(G)`; L10–L12 would additionally show that Julia's block matrices *present* `BC_n(G)`. Only then does a Theorem-5.2 certificate become a *proof* for groups where the direct model is out of kernel reach (S₅, S₆, D₇, A₅: sparse certificates already exist in `SparseInstances`); for S₃, S₄, C₂×S₃ the direct model already proves the group, and §1/§4 are a consistency check between the two routes.
9. **Not done / not verified (§9):** no formal proof of Theorem 5.2 or Lemma 5.1; explicit `Ψ`-certificates for `S₄`, `C₂×S₃` need GAP-derived column labels that are not in the repository; I did not read refs [5], [7], [8], [11], [12].
10. Commands to reproduce everything: §10. A mistake of mine worth knowing: a plain `lake build` runs `SNFCert.Instances` and `SNFCert.InstancesC2S3` **in parallel** (≈ 7 GB each) — I stopped it at 12 GB used and rebuilt sequentially.

## 1. Step 1 — the cheap cross-corollary (`SNFCert/Roadmap/Thm52Cross.lean`)

```lean
theorem thm52_S3_iso_BCModel   : Nonempty (Coker (SparseMat.toMat 10 7  Data.Sparse.S3.A)    ≃+ BCModel 2 s3E)
theorem thm52_S4_iso_BCModel   : Nonempty (Coker (SparseMat.toMat 54 32 Data.Sparse.S4.A)    ≃+ BCModel 2 s4E)
theorem thm52_C2S3_iso_BCModel : Nonempty (Coker (SparseMat.toMat 59 42 Data.Sparse.C2xS3.A) ≃+ BCModel 2 c2s3E)
```
**PROVED**: `lake build SNFCert.Roadmap.Thm52Cross` is green and `#print axioms` lists `propext, Classical.choice, Quot.sound` for all three.
The proofs are three-line compositions: `S3_sparse_group`/`S4_sparse_group`/`C2xS3_sparse_group` (Julia matrix ≃ explicit group, from `SparseInstances`) with the *inverse* of
`BC2_S3`/`BC2_S4`/`BC2_C2S3` (model ≃ the same explicit group, from `BC/BC2*.lean`), adjusting the torsion-invariant list shapes
(`s3GroupEquiv` here, `S4cert.groupEquiv`, `C2S3cert.groupEquiv` from the existing modules). I used the sparse certificates for the Julia side
(the module `SparseInstances` covers eight groups and builds in 146 s) and did not import the dense `SNFCert.Instances*`. The import closure still contains the heavy model modules
`SNFCert.BC.Stage.S4` / `Stage.C2xS3` (they are what proves `BC2_S4`, `BC2_C2S3`); those were built once, one at a time (see §10 for the times).

**What it says, in plain words.** Two finitely presented abelian groups — one from the 10×7 / 54×32 / 59×42 matrix that Julia produced from Theorem 5.2, one from the 26×11 / 542×107 / 163×68 matrix that
Lean computes from the definition — are isomorphic, because both were separately proved isomorphic to the same explicit group (`ℤ/2`, `(ℤ/2)³`, `(ℤ/2)⁵×ℤ/4`).
**What it does not say.** (i) The isomorphism is whatever the composition happens to be; it is *not* induced by `Ψ`/`Φ` and is not natural. (ii) It says nothing about other `G` or `n`, and nothing about
the *matrices* (their row lattices need not be related by any simple map; only the quotients are isomorphic). (iii) It does not close the gap "Julia's matrix = the Theorem 5.2 presentation": for that
gap what it gives is a consistency check that no Theorem-5.2 computation has been *contradicted* by the direct definition for these three groups. (The stronger statement for `S₃` is in §4.)

## 2. Sources, and what I could not read

* **Paper**: `curl` of `https://arxiv.org/abs/2112.12801` returned HTTP 200 and so did `https://arxiv.org/pdf/2112.12801` (207 641 bytes, 19 pages; only version v1, 23 Dec 2021; earlier sessions got 403, this time no workaround was needed).
  Each file was downloaded once into its own scratch directory and never executed. I read **all 19 pages** (as page images). I did **not** read references [7] (Kontsevich–Pestun–Tschinkel), [8], [12] (Kresch–Tschinkel), [5], [11], on which the paper leans (E1, E6, E16 depend on them).
* **Student's notes** `docs/paper_notes/02_el_paper.md` (Spanish): used as a cross-check of my reading; I compared its statements of §2–§6.5 with the PDF (including the numerical data of §6.2–§6.4, which match the PDF's tables and formulas) and found them faithful, with the exception listed in §6 (E7); I did not audit its own computations (`03`, `04`).
* **Julia repository**, public, cloned into `vendor/groups` (gitignored) at the pinned commit `055d1b5` (HEAD there): read `bc/BurnsideC.jl` (`bn_quotient`, `bc`, `bc_structure`), `bc/bc_structure.g`, `bc/verify_certificates.jl`. Nothing was modified or pushed there.
* Lean files read: `SNFCert/BC/Model.lean`, `BC2S3/S4/C2S3.lean`, `Presentation.lean`, `Sparse/*`, `SparseInstances.lean`, `Core.lean`, `Checker.lean`; reports `C2`, `C8`; spec `docs/spec/bc_definition.md`.

## 3. Mathlib: what already exists (searched in `.lake/packages/mathlib`, tag `v4.35.0`)

| need | Mathlib (exact names / paths) | verdict |
|---|---|---|
| Möbius function of a locally finite order, recursive definition | `Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean`: `IncidenceAlgebra.mu`, `mu_apply`, `mu_self`, `mu_eq_neg_sum_Ico_of_ne`, `mu_eq_neg_sum_Ioc_of_ne` | **exists**; `mu_apply` is literally the recursion of the paper's (2.1) |
| `Σ_{x∈[a,b]} μ(a,x) = δ`, `Σ_{x∈[a,b]} μ(x,b) = δ` | `sum_Icc_mu_right`, `sum_Icc_mu_left`; `mu_mul_zeta`, `zeta_mul_mu` (both-sided inverse, via `mu_eq_mu'`) | **exists** |
| Möbius inversion | `moebius_inversion_top`, `moebius_inversion_bot` — **require `OrderTop` / `OrderBot`** | **partial**: `𝓗` has a bottom (`1`) but the paper sums over `H′ ≥ H` ("upwards"), and 𝓗 has no top in general |
| duality, products | `mu_toDual`, `mu_prod_mu`, `eulerChar` | exists, not needed |
| `Fintype → LocallyFiniteOrder` | `Fintype.toLocallyFiniteOrder` (`Mathlib/Order/Interval/Finset/Defs.lean`), an `abbrev`, **not an instance**; `LocallyFiniteOrder` is a `Subsingleton`, so `mu` does not depend on the choice | exists |
| Weisner / crosscut / Hall's theorem | none (`grep -ril "weisner\|crosscut"` in Mathlib: no hit) | **missing** → proved here |
| `μ` depends only on the interval; `μ` of a sub-interval / sub-poset | none (only `mu_toDual`, `mu_prod_mu`) | **missing** → `mu_map` proved here |
| number-theoretic μ | `Mathlib/NumberTheory/ArithmeticFunction/Moebius.lean` | irrelevant |
| characters of finite abelian groups, Pontryagin duality | `Mathlib/Analysis/Fourier/FiniteAbelian/PontryaginDuality.lean`: `AddChar.doubleDualEquiv`, `exists_apply_ne_zero`, `complexBasis`, `AddChar.circleEquivComplex`; `Mathlib/Algebra/Group/AddChar.lean` | exists, but **no annihilator / character-extension lemma** (`grep annihilat` in these files: no hit) → needed for Lemma B (§7, L6) |
| `Subgroup.inclusion`, `Subgroup.centralizer`, `Subgroup.normalizer`, orbit–stabiliser | `Mathlib/Algebra/Group/Subgroup/Defs.lean`; `MulAction.card_orbit_mul_card_stabilizer_eq_card_group` (`GroupTheory/GroupAction/Quotient.lean`) | exists |

## 4. Step 5 — `Ψ` on the 11 symbols of `SC₂(S₃)`, and an explicit kernel-checked isomorphism

**The 11 symbols** (order of `s3E.tab.symbols 2`, printed by `lake env lean --run SNFCert/BC/Dump.lean S3 2 symbols`; characters are value lists mod `D = 6` on the sorted elements of `H`, as in `certs/oracle/direct_symbols_S3_n2.txt`):

| col | `H` | `β` | col | `H` | `β` |
|---|---|---|---|---|---|
| x0 | `C₂ᵃ` = `{id, (2 3)}` (`1 2 3,1 3 2`) | `(3)` | x6 | `C₃` | `(2,2)` |
| x1 | same `C₂ᵃ` | `(3,3)` | x7 | `C₃` | `(2,4)` |
| x2 | `C₂ᵇ` = `{id, (1 2)}` (`1 2 3,2 1 3`) | `(3)` | x8 | `C₃` | `(4,4)` |
| x3 | `C₂ᵇ` | `(3,3)` | x9 | `C₂ᶜ` = `{id, (1 3)}` (`1 2 3,3 2 1`) | `(3)` |
| x4 | `C₃` | `(2)` | x10 | `C₂ᶜ` | `(3,3)` |
| x5 | `C₃` | `(4)` | | | |

(`Y = H` for all; `Z_{S₃}(H) = H` for every abelian `H ≠ 1`.)

**What `Ψ` does.** `Ψ(H,Y,β) = Σ_{H′ ≤ H, H′ ≠ 1, β|_{H′} zero-free} (H′,Y,β|_{H′})`. Every abelian subgroup of `S₃` has prime order, so the only `H′ ≠ 1` below `H` is `H` itself and `Ψ` is the **identity on the 11 symbols**; likewise `Θ₂ = 0` always (`H̄ = ker(b₁−b₂) = 1`), so `BC₂′(S₃) = BC₂(S₃)` *literally* (same relation lattice; also COMPUTED, §5). The whole content of Theorem 5.2 for `S₃` is therefore Lemma 5.1: pass from "symbols of all conjugates of `H`" to "`B₂(H)` modulo the stabiliser".

**The two matrices.** Model: `A₁` = `toMat 26 11 Data.BCModelS3.A` (rows = relations (C) for all `g`, (V), (B2); proved equal to `relMatrix 26 11 S3rows` by `S3_rows_dense`/`S3bc_A`). Julia: `A₂` = `SparseMat.toMat 10 7 Data.Sparse.S3.A`
= `[C₂,C₂]` block (2 generators `(0,1),(1,1)`; rows `x₂−x₁` [(4.1)/(D)] and `x₂` [(V), since `2b=0`]; the conjugation by `N∩N = ⟨(12)⟩` acts trivially on `Ĉ₂`, so no (C)-row) and `[C₃,C₃]` block (5 generators `(0,1),(0,2),(1,1),(1,2),(2,2)`; rows `x₃−x₁`, `x₅−x₂` [(D)], `x₄` [(V)], `x₄−x₃−x₅` [(B)], plus the conjugation `b↦−b` of `N=S₃`: `x₁−x₂`, `x₃−x₅` and their negatives — 2 + 8 = 10 rows in all). **Julia's column labelling** (multisets of `n=2` elements of `{zero, 1, 2}` in lexicographic order, `bn_quotient`, `BurnsideC.jl:409`) is as I used; the assignment *model symbol ↔ Julia column* is the map `Q` below.

**The certificate** (`scripts/r4_psi_s3.py` → `SNFCert/Roadmap/PsiS3Data.lean`, untrusted; `PsiS3.lean`, trusted-by-kernel). `Q : 11×7`, `x0,x2,x9 ↦ c0`, `x1,x3,x10 ↦ c1`, `x4 ↦ c2`, `x5 ↦ c3`, `x6 ↦ c4`, `x7 ↦ c5`, `x8 ↦ c6` (= `Ψ` = id, then conjugacy-class representative); `R : 7×11` its section `c0,c1,c2,…,c6 ↦ x0,x1,x4,x5,x6,x7,x8`;
`P₁ (26×10), P₂ (10×26), M (7×10), N (11×26)` with entries in {−1,0,1} (`M = 0`, because `R Q = 1`). `PresentedIso.lean` proves (generic, 40 lines):

```lean
def cokerEquivOfCert (A₁ : Matrix (Fin m) (Fin n) ℤ) (A₂ : Matrix (Fin m') (Fin n') ℤ)
    (Q : Matrix (Fin n) (Fin n') ℤ) (R : Matrix (Fin n') (Fin n) ℤ)
    (P₁ : Matrix (Fin m) (Fin m') ℤ) (P₂ : Matrix (Fin m') (Fin m) ℤ)
    (M : Matrix (Fin n') (Fin m') ℤ) (N : Matrix (Fin n) (Fin m) ℤ)
    (h1 : A₁ * Q = P₁ * A₂) (h2 : A₂ * R = P₂ * A₁)
    (h3 : R * Q = 1 + M * A₂) (h4 : Q * R = 1 + N * A₁) : Coker A₁ ≃+ Coker A₂
```
and `PsiS3.lean` checks `eq1…eq4` by `decide +kernel` (whole module: ≈ 10 s) and concludes
`thm52_S3_psi_iso : Nonempty (Coker (SparseMat.toMat 10 7 Data.Sparse.S3.A) ≃+ BCModel 2 s3E)` with `#print axioms` = `propext, Classical.choice, Quot.sound`; `PsiS3.equiv_mk` says that on generators the map is `x ↦ x * Q`.
**This answers the brief's question**: a kernel-checkable explicit isomorphism is feasible and small for `S₃` — not as one equation `P·A₁·Q = A₂` (the matrices have different shapes and `A₁ ≠ P·A₂·Q`-type equalities fail because the relation sets differ by redundant rows) but as the four-equation certificate above, the matrix form of "`Q` and `R` induce mutually inverse maps of the quotients".

**Honest limits.** (a) That `Q` is *the* map induced by `Ψ` + Lemma 5.1 rests on my identification of the columns of `A₂` (read off the structure of the two matrices and checked against the Lean symbol dump; the kernel proves that `Q` *is* an isomorphism of the presented groups, not that Julia labels its characters the way I assumed — but any other labelling consistent with `A₁Q ∈ rowspan A₂` would give an equally valid certificate). (b) For `S₄`, `C₂×S₃` the same recipe needs, for each class `[H,Y]`, Julia's coordinates (`Hgens`) and conjugation matrices (`mats`), which are produced by GAP's `IndependentGeneratorsOfAbelianGroup` in `bc_structure.g` and are **not stored in the repository** (`certs/` only has the matrices); GAP/Julia are not installed here. There `Ψ` is not the identity (27 of 107 symbols for `S₄`, 20 of 68 for `C₂×S₃`, §5), so `Q` is not a 0/1 matrix. Size-wise the Lean side looks feasible with the sparse machinery of C1 (`P₁` is 542×54 for `S₄`); I did not try. (c) This is a statement about `n = 2` and one group.

## 5. Computational evidence (Python, standard library; `python3 -I`)

**5.1 `scripts/r4_psi_check.py`** — the content of Theorem 5.2 on the model's own symbols (reuses C8's independent implementation `scripts/audit_bc_py.py`). Output of the default run (`ALL OK`, 2 s in total):

| `G` | `n` | #symbols | `Ψ ≠ id` on | `R_BC = R_BC′` (lattices) |
|---|---|---|---|---|
| S₃ | 2, 3 | 11, 18 | 0, 0 | yes, yes |
| C₃ / C₄ / D₅ | 2 | 5 / 11 / 24 | 0 / 5 / 0 | yes |
| **S₄** | 2 | 107 | 27 | yes |
| **C₂×S₃** | 2, 3 | 68, 145 | 20, 59 | **no**, yes |
| C₂×C₂ / C₂³ | 2 | 15 / 112 | 3 / 42 | yes |
| **C₃×C₃**, **C₂×C₄** | 2, 3 | 64, 200; 68, 185 | 24, 128; 38, 122 | **no**, yes ; **no**, yes |
| D₄ / Q₈ / A₄ | 2 | 39 / 31 / 35 | 11 / 15 / 3 | yes |

In all 17 rows: `Ψ∘Φ = Φ∘Ψ = Id` on the free module, `Ψ(R_BC) ⊆ R_BC′` and `Φ(R_BC′) ⊆ R_BC` (membership tested row by row against a canonical HNF); hence `Ψ(R_BC) = R_BC′` and `Ψ` induces `BC_n(G) ≅ BC′_n(G)`.
The three `no` rows are exactly the cases C8 found where `Θ₂` changes the lattice (C₂×S₃, C₃×C₃, C₂×C₄ at `n=2`): there `Ψ` really maps the lattice with `Θ₂` onto the lattice without it — a non-trivial check of the paper's computation (5.5)/(5.6).
**Negative controls** (`--mutant theta_kerbi`: `Θ₂` restricted to `ker b_i` instead of `ker(b_i−b_j)`; `--mutant theta_plus`: wrong sign): the check **fails** for `theta_kerbi` on C₂×S₃, C₃×C₃, C₂×C₄ and for `theta_plus` on C₃×C₃, C₂×C₄, but does **not** detect `theta_plus` on C₂×S₃ (the same blind spot C8 reported as F1). So the check strengthens F1 modestly: a wrong `Θ₂` *kernel* is detected by all three Θ₂-sensitive groups, a wrong *sign* only by two.
This is evidence for the **statement** of Theorem 5.2 on these cases, not a proof; it also supports that the Lean model's `relationRows` agrees with the paper's (B2).

**5.2 `scripts/r4_extra_vanishing.py`** — is (4.3) a consequence of (C),(V),(B2)? The paper quotes it from [8, Prop. 4.7], uses it for Prop. 4.1, and the Lean model does **not** impose it. Adding the row `(H,Y,β) = 0` whenever some nonempty sub-multiset of `β` sums to zero leaves the canonical HNF of the relation lattice **unchanged in all 25 tested cases** (S₃ n≤4, C₃ n≤4, C₄ n≤4, D₅ n≤3, S₄ n≤3, C₂×S₃ n≤3, C₂×C₂ n≤4, C₃×C₃ n≤3, C₂×C₄ n≤3, D₄, Q₈, A₄ n=3), although (4.3) kills 1–126 symbols each time. Consistent with Julia's `extra_vanishing` experiment.

**5.3 `scripts/r4_check_mobius.py`** — Lemma 2.1 (all `H″ ≤ H′ < G`) and Corollary 2.2 (all `H, H′, H″`) verified by brute force on ℤ/6, ℤ/4, ℤ/9, (ℤ/2)², (ℤ/3)², ℤ/2×ℤ/4, ℤ/2×ℤ/6, (ℤ/4)², (ℤ/2)³, (ℤ/3)³, ℤ/2×ℤ/2×ℤ/3 (e.g. 54 + 509 cases for (ℤ/4)²; `μ(1,(ℤ/2)³) = −8`).

## 6. Step 2 — critical reading of §2–§5

### 6.1 The proofs, in my own words (and where each step is formalised)

**(D1) Möbius inversion, §2.** Order 𝓗 (abelian subgroups, `⊆`) by a linear extension (e.g. by `|H|`). The matrix `Z[H′,H] = [H′ ⊆ H]` is unitriangular, so `Ψ = Z` is invertible over ℤ; `μ` are the entries of the inverse. The paper's recursion `μ(H″,H) = −Σ_{H″⊆H′⊊H} μ(H″,H′)` (varying the *second* argument) is the statement `M·Z = 1` read on one side, whereas `Ψ∘Φ = Id` needs `Σ_{H″⊆H′⊆H} μ(H′,H) = δ` (varying the *first* argument): they define the same function because a one-sided inverse of a square matrix is two-sided (Mathlib: the private lemma `mu_eq_mu'`, used for `zeta_mul_mu`, `sum_Icc_mu_left`). *Lean:* `phi_psi`, `psi_phi` (both directions, `Mobius.lean`), **PROVED**, for any finite poset.

**(Lemma 2.1) = dual Weisner.** For `H″ ⊆ H′ ⊊ G`: `Σ_{H∩H′=H″} μ(H,G) = 0`. *Proof (mine, written in the Lean docstring of `weisner_inf`):* `[x⊓a = c] = Σ_{y∈[c,x⊓a]} μ(c,y) = Σ_{y∈[c,a], y≤x} μ(c,y)`; summing `μ(x,⊤)` over `x` and swapping, the inner sum is `Σ_{x≥y} μ(x,⊤) = [y = ⊤]`, which is `0` because `y ≤ a < ⊤`. Only `⊓`, a top, and `Σ_{[a,b]} μ = δ` are used. *Lean:* `weisner_inf` (any finite lattice with top; no hypothesis `c ≤ a` is needed since for `c ≰ a` the sum is empty), `lemma_2_1` (subgroup lattice of a finite group; the paper's abelian hypothesis is not used). **PROVED.**

**(Corollary 2.2).** Rearrange `Σ_{H̃⊆H}μ(H̃,H)·Σ_{H̃′⊆H′, H̃′∩H̃=H″} μ(H̃′,H′)`. If `H̃∩H′ ⊊ H′` the inner sum vanishes by Lemma 2.1 (ambient group `H′`, subgroup `H̃∩H′`; it is empty if `H″ ⊄ H̃`). Otherwise `H′ ⊆ H̃`, so `H̃′∩H̃ = H̃′` and the inner sum is `μ(H″,H′)`; what remains is `μ(H″,H′)·Σ_{H′⊆H̃⊆H} μ(H̃,H) = μ(H″,H′)·[H′=H]`. (Case `H′ ⊄ H` is covered by the first branch for every `H̃ ⊆ H`; the paper's proof does not say so.) Used only in Prop. 6.2. *Lean:* not done (L1b); the interval form of Weisner it needs (`weisner_inf_le`) is proved.

**(§3–§4) definitions.** `S_n(G)`: `n`-multisets of characters generating `G^∨`; `SC_n(G)`: triples `(H,Y,β)`, `1 ≤ r ≤ n` nonzero characters; `BC_n(G) = SC_n(G)/((C),(V),(B2))`. See E1–E6 below for what needs care.

**(Prop. 4.1).** (4.3) with `I` = `ord(b₁)` copies of `b₁` gives `(H,Y,(b₁,…,b₁,b₂,…)) = 0`, (4.1) shortens it, so reduced symbols of length `r ≤ n−ℓ` vanish; reduced symbols have `r ≤ |H|−1`. Depends on (4.3) (E6).

**(Lemma 5.1).** `B_n([H,Y]) ≅ B_n(H)/(C_{(H,Y)})`. Map (5.4): conjugate `(H′,Y′,β′)` to the representative with some `g`, pad with `n−r` zeros. Independent of `g` (the difference `g′g⁻¹` lies in `N_G(H)∩N_G(Y)`, killed by `(C_{(H,Y)})`); respects (C) by construction; respects (V),(B2′) because conjugation is additive and the identities (D) `(b,b,…)=(0,b,…)`, (Bl) `(b₁,b₂,…) = (b₁−b₂,b₂,…)+(b₁,b₂−b₁,…)`, (V) `(b,−b,…)=0` hold in `B_n(H)`. Inverse: delete zeros (compatible with (B) and `(C_{(H,Y)})`). See E1, E2 for what these identities must be.

**(§5.4) the poset of symbols, `Ψ`, `Φ`.** `s′ ≤ s ⇔ Y′=Y, H′⊆H, β′=β|_{H′}` (only genuine symbols are elements, so "zero if `β|_{H′}` has a zero" is built in). The lower set `{H′ ⊆ H : β|_{H′} zero-free}` is *upward* closed in `[1,H]` (if `b|_{H″}=0` then `b|_{H′}=0` for `H′ ⊆ H″`), but every interval `[s′,s]` is isomorphic to `[H′,H]`; so Möbius inversion on the symbol poset, with `μ_{Sym}(s′,s) = μ_𝓗(H′,H)`, gives `Ψ∘Φ = Φ∘Ψ = Id`. (Check: `Σ_{H′∈[H″,H]} μ(H′,H) = δ` and all `H′ ≥ H″` stay zero-free.) The paper says "see Section 2", which is stated for 𝓗 — the step through interval isomorphism is unwritten (E12). *Lean:* `phi_psi/psi_phi` + `mu_map` (done) + L3 (not done).

**(Theorem 5.2).** Both maps respect (O), (C) (restriction commutes with conjugation), (V) (a pair `b_i+b_j=0` restricts to a pair summing to 0: either a zero appears — dropped — or (V) applies in `BC′`), and the case `b₁=b₂` of (B2) term by term.
*`Ψ` respects (B2), `b₁ ≠ b₂`:* put `H̄ = ker(b₁−b₂)`. For `H′ ⊄ H̄`, `b₁|≠b₂|` and `β₁|,β₂|,β|` are zero-free, so (B2′) in `BC′` gives `(β|)′ = (β₁|)′+(β₂|)′`. For `H′ ⊆ H̄`, `b₁|=b₂|`, so `β₁|,β₂|` contain the zero `b₁|−b₂|` (dropped) and (5.1) turns `(H′,Y,β|)′` into `(H′,Y,(b₂|,b₃|,…))′`; the sum over `H′ ⊆ H̄` is exactly `Ψ(Θ₂)`, and if some `b_i ∈ ⟨b₁−b₂⟩` then `β|_{H̄}` has a zero (Lemma B), `Θ₂` is absent, and the sum over `H′ ⊆ H̄` is empty. So `Ψ(s) = Ψ(β₁)+Ψ(β₂)+Ψ(Θ₂)` in `BC′`.
*`Φ` respects (B2′):* `Φ(s′) − Φ(β₁′) − Φ(β₂′) = Σ_{H′⊆H} μ(H′,H)[(H′,Y,β|) − (H′,Y,β₁|) − (H′,Y,β₂|)]`; for `H′ ⊄ H̄` apply (B2) in `BC_n(G)` to `(H′,Y,β|_{H′})`: the bracket equals its `Θ₂` term `(H′∩H̄,Y,β|_{H′∩H̄})` (zero if it has a zero — Lemma B again, now for `δ|_{H′}`, with `ker(δ|_{H′}) = H′∩H̄`); for `H′ ⊆ H̄` the bracket is the symbol itself, i.e. also `(H′∩H̄,Y,β|)`. Hence the residual is `Σ_{H″⊆H̄} (Σ_{H′⊆H, H′∩H̄=H″} μ(H′,H)) (H″,Y,β|_{H″})`, and every inner coefficient is `0` by Lemma 2.1 (ambient group `H`, `H′ := H̄ ⊊ H` because `b₁≠b₂`) — after identifying `μ_𝓗(H′,H)` with the Möbius function of the subgroup lattice of the abelian group `H` (E10).
*Conclusion:* `Φ(R_BC′) ⊆ R_BC` gives `R_BC′ = Ψ(Φ(R_BC′)) ⊆ Ψ(R_BC) ⊆ R_BC′`, so `Ψ(R_BC) = R_BC′` and `Ψ` induces `BC_n(G) ≅ BC′_n(G)`. (Step stated nowhere in the paper.) **COMPUTED** on 17 `(G,n)` (§5.1); **not formalised**.

**(Decomposition (5.2)).** Every relation (C),(V),(B2′) is supported on symbols with a fixed `G`-class `[H,Y]`, so `BC′_n(G) = ⊕_{[H,Y]} B_n([H,Y])`.

### 6.2 Gaps, ambiguities and errata

Severity: **A** = could change a mathematical statement/formal definition, **B** = an unwritten step needed for a formal proof, **C** = typo/cosmetic. "Model" = does it affect `SNFCert/BC/Model.lean`?

| id | where (paper p.) | issue | sev. | Model? |
|---|---|---|---|---|
| E1 | §3 (B), p.5 | Printed "(B): for **all** `β`, `β=β₁+β₂`" is inconsistent with Lemma 5.1's identities: with `b₁=b₂=b`, `β₁=(0,b,…)`, `β₂=(b,0,…)=(0,b,…)`, so (B) says `(b,b,…) = 2(0,b,…)`, while Lemma 5.1 lists `(b,b,…) = (0,b,…)`; together they force `(0,b,…)=0`. With `b₁=b₂=0`, (B) gives `β=2β`, i.e. `β=0` for every tuple with two zeros (**DERIVED**; the student's note is right). The operational `B_n(H)` is the one of Lemma 5.1's proof and of Julia's `bn_quotient` (**READ**: `BurnsideC.jl:428–441`: `(0,0)` skipped; `a==b` row `(b,b,…)−(0,b,…)`; (V) row if `a+b=0`; (B) row only if `a≠b` both nonzero). I did not read [7] to see how KPT state it. | A | **No** (the model uses (4.1),(4.2) only) — but **L11 must define `B_n(H)` operationally** |
| E2 | Lemma 5.1, p.10 | The list "identities in `B_n(H)` by definition" has `(b₁,−b₁,…)=0`; for `b₁=0` this reads `(0,0,…)=0`, which would kill every padded tuple with ≥ 2 zeros (all symbols with `n−r ≥ 2`), contradicting that (5.4) is an isomorphism. It needs `b₁ ≠ 0`; likewise `(b₁,b₁,…)=(0,b₁,…)` is a statement about `b₁≠0` (for `b₁=0` trivial). (**DERIVED**; confirmed by `a != 1 && b != 1` in Julia.) | A | No |
| E3 | (V), p.6 | "`b₁+b₂=0` for some characters `b₁,b₂` in `β`" can be read with `b₁,b₂` two **positions** (equal values allowed) or two **distinct values**/or literally any two entries including `b₁=b₂=b` with `2b=0` from a single position. The model uses positions `i<j` (`relV`). The paper's own §6.5 forces this: `B₂([(H₂,H₂)]) = (ℤ/2)²` for `H₂=C₂²`, where every character has order ≤ 2 — under the "single position, `b+b=0`" reading every symbol would vanish (**READ** p.17). For `n ≥ 2`, a symbol containing an order-2 character `b` once and with `r<n` is killed anyway (extend by `(b,b)`), so the readings differ only at `r=n`, e.g. `n=1`. | A | **Yes, and the model is right** (positions); documented in spec §1 |
| E4 | (C), p.6 | "for all `H,Y,β` … `β^g` is the image of `β` under conjugation by `g`": direction (`b^g(h′)=b(g⁻¹h′g)`) and "for all `g∈G`" are implicit. Either direction gives the same relation set when `g` ranges over `G`. | C | No |
| E5 | (B2)/(4.2), p.6 | Side condition "`b_i ∈ ⟨b₁−b₂⟩` for some `i`" vs. the `Θ₂` term `β̄=β|_{H̄}` requiring `β̄` zero-free: the equivalence *Lemma B* — for characters `b,δ` of a finite abelian `H`: `b|_{ker δ}=0 ⇔ b∈⟨δ⟩` — is used (Theorem 5.2's proof, "uniformly") but never stated or proved. True by Pontryagin duality (`b` factors through `δ(H) ⊂ ℂ^×`, a finite cyclic group, whose characters are powers). Also "`ker(⟨b₁−b₂⟩)`" must be read as `ker(b₁−b₂)`. | B | Model uses the span-condition as in the paper; `Tests.lean` proves agreement with "`β|_{ker δ}` has a zero" for S₃ n=2,3, C8 checked 17 configurations in Python. Not a theorem in Lean. |
| E6 | (4.3), p.7 | "(V) implies (4.3)" is quoted from [8, Prop. 4.7] — a different setting; not proved here, used for Prop. 4.1. | B | Model does **not** impose (4.3). **COMPUTED** (§5.2): lattice unchanged in 25 cases. If (4.3) were *not* a consequence in general, the paper's `BC` could be a proper quotient of the model's. |
| E7 | Prop. 4.1 / notes | The paper's proof is fine (`I` = `ord(b₁) ≤ ℓ` copies). The **student's note** (`02`, §4.4) justifies `ℓ·b₁=0` by "`ord(b₁) | exp(H) | ℓ`", false in general (`S₃`: `ℓ=3`, `H=C₂`); harmless because (4.3) only needs a *sub*-multiset. | C | No |
| E8 | Conj. 4.2, p.8 | Read literally, `cd(G) ≤ log₂|H|` for a maximal abelian `H` fails for `G=C₃`: the paper itself states `BC₂(C₃)=ℤ` (p.8) so `cd(C₃) ≥ 2 > log₂ 3` by (4.4); same for `S₃` (`BC₂=ℤ/2`, `H=C₃`). (Matches the student's table; the value `BC₃(ℤ/7)=ℤ/2` used there is **READ** from the student's notes (`02` §4.5, `03` §8), I did not recompute it.) Probably a missing ceiling or `+1`. | A (for the conjecture) | No |
| E9 | proof of Thm 5.2, pp.12–13 | Labels swapped: "Ψ is compatible with (B2′)" should read "(B2)" (it maps (B2)-relations to (B2′)-consequences) and "Φ respects (B2)" should read "(B2′)". | C | No |
| E10 | proof of Thm 5.2, p.13 | The `Φ`-half is a 3-line sketch: (i) only the `Θ₂` terms are mentioned; the cases `H′⊆H̄` (bracket = the symbol itself) and `b_i|_{H′} ∈ ⟨…⟩` (term dropped) are absorbed by the zero convention and Lemma B (E5); (ii) "`μ(H′,H)` equals the corresponding value of the Möbius function of the subgroup lattice of the abelian group `H`" needs: subgroups of an abelian group are abelian (so `[H′,H]` in 𝓗 *is* the interval in `Sub(H)`) and `μ` depends only on the interval (`mu_map`, **PROVED** generically). | B | No |
| E11 | (5.5), p.12–13 | `H′⊆H∩H̄` is `H′⊆H̄`; stray prime in `b′_r` in the displayed formula. | C | No |
| E12 | §5.4, p.11 | "`Ψ∘Φ=Φ∘Ψ=Id` (see Section 2)": §2 is for 𝓗, but the maps live on symbols; needs the interval isomorphism `[s′,s]≅[H′,H]` (stated) and `μ` depending only on the interval (not stated). Also the final step "both respect relations ⇒ isomorphism of quotients" (`Ψ(R_BC)=R_BC′`, §6.1) is unwritten. | B | No |
| E13 | Cor. 2.2, p.4 | Case `H′ ⊄ H` and the case `H″ ⊄ H̃` are not mentioned (both give empty/vanishing inner sums). | C | No |
| E14 | (6.1), (1.1), (5.2) | The sums must exclude `H=1` (no symbols with `H=1`: `r ≥ 1` nonzero characters; (V) mentions `H=1` vacuously). With the operational `B_n`, `B_n(1)=ℤ·(0,…,0)≠0`, so (6.1)'s summand `H″=1` must be omitted — Julia/GAP does: `bc_structure.g` keeps `Size(H) > 1`. | B | No (`Model.symbols` filters `H ≠ [1]`) |
| E15 | §6.4, p.16 | `A₅=⟨(1,2,3)(3,4,5)⟩` has a lost comma (a single 5-cycle would not give `A₅`) — **READ** p.16, confirms the student's note. | C | No |
| E16 | §6.5, p.18 | The `Ψ`-image printed for the class of `[X↷G]−[ℙ²↷G]`, `(C₃,C₃,(1,1)) − (C₃,C₂×C₃,(1,2))`: the second term is formally the `H′=C₃` contribution of `Ψ((C₂×C₃,C₂×C₃,((0,1),(1,2))))` (`Y` is kept), but `1+2=0` in `ℤ/3`, so by (V) it is `0` in `BC′`; `Ψ` of that last term also contains `(C₂×C₃,C₂×C₃,((0,1),(1,2)))′` itself, and the images of the other terms are not displayed. So the printed formula is consistent with the definition of `Ψ` but not a reduced form. I did not re-derive the class (needs `Burn₂(G)→BC₂(G)`, not in the model). The student's note (ii) is this observation. (**DERIVED**, not checked by computation.) | C | No |

### 6.3 The printed definition (paper p. 5–6) against `SNFCert/BC/Model.lean` — what C8 could not check

C8 had no access to the PDF ("not the spec against the paper"). With p. 5–6 in hand, line by line (**READ** from the PDF, compared with the `REVIEW:` docstrings of `Model.lean`):

| paper | model | agrees? |
|---|---|---|
| generators `(H,Y,β)`: `H ⊆ G` abelian, `Y` with `H ⊆ Y ⊆ Z_G(H)`, `β=(b₁,…,b_r)` **nontrivial** characters of `H`, `1 ≤ r ≤ n`, **generating** `H^∨` | `Sym`, `symbols`, `symbolsOfH` (`nz` = nonzero characters; `generates`; `ys := ysOf H`; `range n`, `msets nz (r+1)`); `H ≠ 1` filter | yes (`H=1` has no symbols, E14) |
| (O) `β = β^σ` | `β` is a sorted multiset (`sortBy lexLt`) | yes |
| (C) `(H,Y,β)=(gHg⁻¹,gYg⁻¹,β^g)` | `relC`, for every `g ∈ G` | yes (E4) |
| (V) `=0` if `H=1` or `b₁+b₂=0` for two characters in `β` | `relV`, positions `i<j` | yes under the positions reading (E3, forced by §6.5) |
| (4.1) `b₁=b₂`: `(H,Y,(b₁,…,b_r)) = (H,Y,(b₂,…,b_r))` | `relB2`, branch `bi == bj`: `(H,Y,β) − (H,Y,eraseAt β j)` | yes |
| (4.2) `b₁≠b₂`: `(H,Y,β) = (H,Y,β₁)+(H,Y,β₂)` if some `b_i ∈ ⟨b₁−b₂⟩`; **`… + (H̄,Y,β̄)`** otherwise (`Θ₂`, **plus sign on the right-hand side**) | row `base − (H̄,Y,β|_{H̄})` with `base = s − s₁ − s₂`, i.e. `s = s₁+s₂+Θ₂` | **yes, including the sign of `Θ₂`** (the residual item of C8's F1 and of NOTES.md: "to be read by the student in the paper: the statement of (4.2) itself") |
| `β₁=(b₁−b₂,b₂,b₃,…)`, `β₂=(b₁,b₂−b₁,b₃,…)`, `H̄=ker(⟨b₁−b₂⟩)`, `β̄=β|_{H̄}` | `s1 := setAt β i δ`, `s2 := setAt β j (csub bj bi)`, `Hbar := H.filter (Chr.val H δ · == 0)`, `restrictChr` | yes (positions `i<j` via (O)) |

So the statement of the definition in the Lean model *is* the one printed in the paper (modulo the reading choices E3/E5). What remains unchecked is (4.3) as a consequence (E6, computed on 25 cases) and the correctness of the implementation, which C2/C7/C8 and §5 test but do not prove.

**Net effect on the Lean definition.** `BCModel` implements §4 literally with the positions reading of (V) and the paper's side condition for `Θ₂`; none of E1–E16 asks for a change. E3 is the one place where a different *reading* would change the group, and the paper's §6.5 selects the one implemented. What E1/E2/E14 change is the *definition of `B_n(H)`* that a formal Lemma 5.1 needs (L11 below).

## 7. Step 3 — formalisation roadmap for "Theorem 5.2 ⇔ the direct definition"

### 7.1 Lemmas, exact statements, status

Statements are in `experiments/R4/RoadmapSkeleton.lean` (type-checked with `lake env lean`, contains `sorry`, **not** imported by the root, **not** part of the build); proved items are in `SNFCert/Roadmap/`. Sizes are my estimates (lines of Lean 4/Mathlib, including auxiliary lemmas).

| id | statement (informal) | Lean statement | Mathlib already has | status / size / difficulty | needs |
|---|---|---|---|---|---|
| **L0** | `Ψ,Φ` inverse on any finite poset | `phi_psi : phi (psi c) = c`, `psi_phi`, `psiPhiEquiv : (P → ℤ) ≃ₗ[ℤ] (P → ℤ)` | `mu`, `sum_Icc_mu_left/right` | **DONE** (`Mobius.lean`) · 70 · easy | – |
| **L1** | Lemma 2.1 (dual Weisner) | `weisner_inf (ha : a ≠ ⊤) : ∑ x ∈ univ.filter (· ⊓ a = c), mu ℤ x ⊤ = 0`; `lemma_2_1 [Fintype (Subgroup G)] (h : H″ ≤ H′) (hne : H′ ≠ ⊤) : ∑ H ∈ univ.filter (· ⊓ H′ = H″), mu ℤ H ⊤ = 0` | none | **DONE** · 45 · easy | L0-style lemmas |
| **L1′** | interval form: `∑_{x ≤ t, x⊓a = c} μ(x,t) = 0` for `¬ t ≤ a`, in a finite lattice **without** top | `weisner_inf_le (t) (ha : ¬ t ≤ a) : ∑ x ∈ univ.filter (· ≤ t), (if x ⊓ a = c then mu ℤ x t else 0) = 0`; `lemma_2_1' (hne : ¬ H ≤ H′) : ∑ K ∈ univ.filter (· ≤ H), (if K ⊓ H′ = H″ then mu ℤ K H else 0) = 0` | none | **DONE** (`Mobius.lean`) · 40 · easy — *this* is the form the paper uses (ambient group `H`, not `G`) | L1 |
| L1b | Corollary 2.2 (Prop. 6.2 only, not needed for Thm 5.2) | `cor_2_2 (h : H″ ≤ H ⊓ H′) : ∑ H̃ ≤ H, ∑ H̃′ ≤ H′, (if H̃ ⊓ H̃′ = H″ then mu H̃ H * mu H̃′ H′ else 0) = if H = H′ then mu H″ H else 0` | none | TODO · 60 · easy–medium | L1′ |
| **L2** | `μ` depends only on the interval | `mu_map (e : α ↪o β) (he : ∀ a b, Icc (e a) (e b) = (Icc a b).map e) : mu ℤ (e a) (e b) = mu ℤ a b` | none | **DONE** (generic) · 25 · easy | – |
| L2′ | instances: `μ_𝓗(H′,H)=μ_{Sub(H)}(H′,H)=μ_{Sub(G)}(H′,H)` for `H` abelian; `μ_{Sym}(s′,s)=μ_𝓗(H′,H)` | `mu_symbol_eq (h : s′ ≤ s) : mu ℤ s′ s = mu ℤ s′.H s.H` (skeleton) | `Subgroup.inclusion`, `Subgroup.map`, `Subgroup.comap` | TODO · 80 · medium (the `Icc` identities for subgroups) | L2, L3 |
| L3 | symbols `Sym G n` (`H` abelian, `H≤Y≤Z_G(H)`, `β : Multiset (Additive (H →* Circle))`, `1≤card≤n`, nonzero, generating), the order `s′≤s`, `Fintype`, `[s′,s] ≃o [H′,H]` | `structure Sym`, `instance : PartialOrder (Sym G n)`, `instance : Fintype (Sym G n)`, `symIccIso` (skeleton) | `Subgroup.centralizer`, `AddSubgroup.closure`, `Subgroup.inclusion`, `Circle` | TODO · 250 · **medium–hard** (β's type depends on `H`; restriction casts; `Multiset.map` of restrictions) | – |
| L4 | `Ψ,Φ` as linear maps of `Sym G n →₀ ℤ`, mutually inverse | `Psi_Phi : Psi ∘ₗ Phi = id`, `Phi_Psi` | `Finsupp.lsum`, `Finsupp.linearEquivFunOnFinite` | TODO · 80 · easy | L0, L2′, L3 |
| L5 | relations (C),(V),(B2),(B2′), `relBC`, `relBC′`, `BC := (Sym →₀ ℤ) ⧸ relBC`; **REVIEW** definitions; bridge to the computational `BCModel` (task C9 foundations) | `inductive RelBC`, `relBC`, `relBC′`, `BC`, `BC′` | `Submodule.span`, `Submodule.Quotient` | TODO · 150 (+ bridge ≈ 300) · medium | L3 |
| **L6** | **Lemma B**: `b|_{ker δ}=0 ⇔ b∈⟨δ⟩` | `lemmaB {H} [CommGroup H] [Finite H] (b δ : Additive (H →* Circle)) : (∀ h, δ.toMul h = 1 → b.toMul h = 1) ↔ b ∈ AddSubgroup.zmultiples δ` | `AddChar.doubleDualEquiv`, `exists_apply_ne_zero`; **no** annihilator lemma | TODO · 100 · medium (route: `b` factors through `δ(H) ≤ Circle`, finite hence cyclic; its characters are powers — `isCyclic_of_subgroup_isDomain`) | – |
| L7 | `Ψ` maps `relBC` into `relBC′` | `Psi_maps_rel : (relBC).map Psi ≤ relBC′` | – | TODO · 300 · hard (case analysis (C),(V),(4.1),(4.2); zero convention via poset) | L3–L6 |
| L8 | `Φ` maps `relBC′` into `relBC` | `Phi_maps_rel : (relBC′).map Phi ≤ relBC` | – | TODO · 300 · **hard** (the `Θ₂` bookkeeping; uses L1′, L2′, L6) | L1′, L2′, L6, L7-style lemmas |
| L9 | **Theorem 5.2, first half** | `theorem52 : BC G n ≃+ BC′ G n` | `Submodule.mapQ`, `Submodule.Quotient.equiv`-style | TODO · 60 · easy | L4, L7, L8 |
| L10 | decomposition (5.2): `BC′ ≃ ⨁_{[H,Y]} B_n([H,Y])` | `BC′_decomp` | `Submodule.quotientPi` (`Mathlib/LinearAlgebra/Quotient/Pi.lean`: quotient of a Pi/direct sum by a family of submodules; the index set of classes `[H,Y]` is finite, so Pi = ⊕) | TODO · 100–150 · medium (reindexing `Sym` by classes) | L5 |
| L11 | **Lemma 5.1** `B_n([H,Y]) ≃ B_n(H)/(C_{(H,Y)})` with the **operational** `B_n(H)` (E1, E2) | `lemma51` | `Subgroup.normalizer`, `MulAction.card_orbit_mul_card_stabilizer_eq_card_group` (not needed) | TODO · 300 · medium–hard (choice of `g`, independence, padding with zeros) | L5, L10 |
| L12 | bridge to Julia's matrix: `A_Julia` presents `⊕ B_n(H)/(C_{(H,Y)})` — Lean must compute the classes `[H,Y]`, `N_G(H)∩N_G(Y)` and its action on `Ĥ` | `rowsAgree`-style certificate for each `G` | `SNFCert/BC/RowAgree.lean`, `Sparse/*` | TODO · ≈ 400 (Lean port of `bc_structure.g` + `bn_quotient`) · medium; **optional** (§7.3) | L9–L11 |

Total remaining ≈ 1 500–2 000 lines (my estimate, not measured), dominated by L3, L7, L8, L11.

### 7.2 Dependency graph

```
 Mathlib: IncidenceAlgebra.mu, sum_Icc_mu_left/right
        │
   L0 (done) ──────────────┐        L1 (done) ── L1′ ── L1b (Cor 2.2, Prop 6.2 only)
        │                  │            │
   L2 (done) ── L2′ ◄──────┼── L3 ──────┤                Pontryagin (Mathlib) ── L6 (Lemma B)
        │         │        │    │       │                              │
        └─────────┴── L4 ◄─┘    L5 ─────┼──────────────────────────────┤
                       │        │       │                              │
                       │        L7 ◄────┼──────────────────────────────┤
                       │        L8 ◄────┴── L1′, L2′, L6 ─────────────┘
                       └───────┬┘
                              L9  (Theorem 5.2: BC ≃ BC′)
                               │
                  L10 (5.2) ───┤
                               L11 (Lemma 5.1) ── L12 (bridge to Julia's matrices; optional)
```

### 7.3 What the roadmap buys

* **L0–L9** give, for every finite `G` and `n`, `BC_n(G) ≃ BC′_n(G)` (the paper's key theorem, formal). On its own this does not shorten any computation: certifying `BC′` for a concrete `G` is a 3-line variant of the model (`relB2` without `Θ₂`) and has the same size (542×107 for `S₄`).
* **L10–L12** are what is needed to *certify Julia's matrices themselves* (the gap named in `CLAUDE.md`): `Coker A_Julia ≃ BC_n(G)`. Julia's block matrices are much smaller (54×32 for `S₄`, 142×68 for `S₅`, 591×259 for `S₆`), and for `S₅`, `S₆`, `D₇`, `A₅` the direct model is probably out of kernel reach (C7 needed staged literals already for `S₄`; **my expectation, not tested**) while `SparseInstances` already certifies the matrices. So the value of the full roadmap is that these *already certified* Theorem-5.2 groups would become proofs about `BC_2(G)` for groups beyond the model.
* **Today's status:** `S₃`, `n=2`: explicit isomorphism proved (§4); `S₄`, `C₂×S₃`: abstract isomorphism proved (§1); all other certified groups: the Theorem 5.2 group is certified, the link to `BC_n(G)` is the paper plus Julia (§5.1 gives computational evidence for the statement of the theorem, not for Julia's code).
* Cheapest next steps in order of value/effort: **L6** (Lemma B; it also upgrades the model's `Tests.lean` equivalence from "checked on S₃" to "true"), **L3/L2′**, then L4; **L1b** is optional (Prop. 6.2 only).

## 8. Step 4 — the new Lean module `SNFCert/Roadmap/Mobius.lean` (details)

* Statements: `psi`, `phi : (P → ℤ) → (P → ℤ)` (coordinate form: `(Ψc)(H′) = Σ_{H≥H′} c H`, `(Φc)(H′) = Σ_{H≥H′} μ(H′,H) c H`), `phi_psi`, `psi_phi`, `psiPhiEquiv`, `sum_swap_Ici`; `indicator_inf_eq`, `weisner_inf_le` (interval form, no top), `weisner_inf`, `lemma_2_1`, `lemma_2_1'` (with `subgroupLFO`, a local `LocallyFiniteOrder (Subgroup G)` from a `Fintype (Subgroup G)`; `LocallyFiniteOrder` is a subsingleton so `mu` is unaffected); `mu_map`.
* Hypotheses: `[PartialOrder P] [Fintype P] [DecidableEq P] [DecidableLE P] [LocallyFiniteOrder P]` (`Fintype` only to write `univ.filter`; the proofs reduce to Mathlib's `sum_Icc_mu_*`). The only external fact used for Weisner is `sum_Icc_mu_left/right`.
* Axioms (`#print axioms`): `propext, Classical.choice, Quot.sound` for `phi_psi`, `psi_phi`, `weisner_inf`, `weisner_inf_le`, `lemma_2_1`, `lemma_2_1'`, `mu_map`. No `sorry`, no `native_decide`, no new `axiom`.
* How to use for the subgroup lattice of a finite abelian group: `lemma_2_1` is exactly the paper's statement with `μ = IncidenceAlgebra.mu ℤ` of `Subgroup G`; for the ambient group `H` *inside* a bigger `G` use `lemma_2_1'` (`t := H`; μ of `Sub(G)` agrees with μ of `Sub(H)` and of 𝓗 by `mu_map` once L2′ is done).

## 9. What I did not do / could not verify

* No formal proof of Theorem 5.2, of Lemma 5.1, of Lemma B, of Corollary 2.2, of `μ_𝓗 = μ_{Sub(H)}`; only the pieces marked PROVED above.
* `Ψ`-explicit certificates only for `S₃`; the identification model symbol ↔ Julia column is mine (§4 limits). For `S₄`/`C₂×S₃` the GAP-derived column labels are unavailable offline.
* §5.1 verifies Theorem 5.2's statement on 17 `(G,n)`, with `n ≤ 3`; it uses C8's `audit_bc_py.py` (an *independent* implementation of the same definition, but written by an AI session as well) — agreement with the paper's `BC` still rests on the definition being read correctly (E3, E5, E6).
* I did not read the references [5], [7], [8], [11], [12]; I cannot say how KPT's `B_n(G)` is stated (E1) or confirm [8, Prop. 4.7] (E6) beyond the computations.
* The estimates of sizes/difficulties in §7 are judgement, not measurements.
* The whole-project `lake build` was run once at the end (not on the very last report edit, which touches no Lean file): green, 9092 jobs, 0 errors (§10).

## 10. Reproduce

```bash
bash scripts/cloud_bootstrap.sh
python3 -I scripts/r4_check_mobius.py                 # Lemma 2.1 / Cor 2.2 brute force, 11 abelian groups
python3 -I scripts/r4_psi_check.py                    # Theorem 5.2 content, 17 (G,n); add --mutant theta_kerbi | theta_plus for controls
python3 -I scripts/r4_extra_vanishing.py              # is (4.3) a consequence of (C),(V),(B2)?  25 cases
python3 -I scripts/r4_psi_s3.py --lean                # regenerates SNFCert/Roadmap/PsiS3Data.lean
lake env lean experiments/R4/RoadmapSkeleton.lean     # statements of the roadmap (sorry warnings only)
# one build at a time (never two heavy modules together: 7-9 GB each):
lake build SNFCert.SparseInstances SNFCert.Roadmap.Mobius SNFCert.Roadmap.PresentedIso SNFCert.Roadmap.PsiS3
lake build SNFCert.BC.BC2S3 && lake build SNFCert.BC.Stage.C2xS3 && lake build SNFCert.BC.BC2C2S3
lake build SNFCert.BC.Stage.S4 && lake build SNFCert.BC.BC2S4 && lake build SNFCert.Roadmap.Thm52Cross
```

**MEASURED** (this container: 4 cores, 15 GB; one `lake build <module>` at a time, log lines `exit=0 (… s)`): `SparseInstances` 146 s; `BC2S3` 66 s; `Stage.C2xS3` 73 s; `BC2C2S3` 32 s; `Stage.S4` 314 s (peak RSS observed ≈ 8.9 GB); `BC2S4` 49 s; `SNFCert.Instances` 170 s; `SNFCert.InstancesC2S3` 230 s (≈ 7 GB each); `Axioms` 18 s; `NegativeTests` 17 s; `Roadmap.Mobius` 3 s; `Roadmap.Thm52Cross` 6 s; `Roadmap.PresentedIso` 5 s; `Roadmap.PsiS3` 5 s.
**Whole project:** `lake build` (root `SNFCert.lean`, now importing the four new `Roadmap` modules) — `Build completed successfully (9092 jobs)`, exit 0, 0 errors; after the last Lean edit (the interval form of Weisner) a final `lake build` rebuilt `Mobius` and the root in 7 s. `grep -n "sorry\|native_decide\|^axiom\|admit" SNFCert/Roadmap/*.lean` has no hit; `#print axioms` of `phi_psi, psi_phi, weisner_inf, weisner_inf_le, lemma_2_1, lemma_2_1', mu_map, thm52_S3_iso_BCModel, thm52_S4_iso_BCModel, thm52_C2S3_iso_BCModel, thm52_S3_psi_iso` is `[propext, Classical.choice, Quot.sound]` in each case (lines in the build log).
**A mistake of mine:** my first whole-project `lake build` started `SNFCert.Instances` and `SNFCert.InstancesC2S3` in parallel (12 GB of 15 GB in use after 1 min); I killed it and rebuilt them one at a time as above (`NOTES.md` already warned that parallel `lake build` can be OOM-killed).

New files: `SNFCert/Roadmap/{Mobius,Thm52Cross,PresentedIso,PsiS3,PsiS3Data}.lean` (root imports added for the first four), `scripts/r4_{check_mobius,psi_check,extra_vanishing,psi_s3}.py`, `experiments/R4/RoadmapSkeleton.lean`, this report. No existing statement, definition or data file was changed.
