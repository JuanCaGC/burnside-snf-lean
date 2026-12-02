# SNFCert — Lean 4 verification of Smith-normal-form certificates (and of combinatorial Burnside groups)

A Lean 4 + Mathlib library, started as a course project (NYU Courant, MATH-GA 2650) by Juan Camilo González C. and now being
packaged so that other people can depend on it. **Status: pre-release (package version `0.1.0` in `lakefile.toml`), API not stable. License: MIT (see `LICENSE`).**

**Reviewing this project? Start with [`REVIEWING.md`](REVIEWING.md)** (what is claimed, how to verify it in a few minutes, what is generated, what was written by AI, what is not proved).

Canonical status: [`docs/STATUS.md`](docs/STATUS.md) (Spanish; facts checked against the tree on 2 Dec 2026: `bash scripts/ci.sh` passes its 14 gates on `master` `a6182d0`, axioms gate 248 declarations; and a cold build from a clean clone of `master` `b8e5b8f` succeeds, ≈ 34 min on the author's Mac). The paper convention is **arXiv v1 (December 2021), `H ≠ 1`, `n ≥ 1`**. Degree `n = 0` is out of scope (decision of the student, 28 Nov 2026), and so is the trivial sector of the 2024 version that an AI audit reported (not checked here; the arXiv listing shows only v1).

## What it is

1. **`SNFCertCore`** — for an integer matrix `A` and an *untrusted* certificate `U * A * V = D` (`U`, `V` unimodular, `D` diagonal),
   the group presented by the rows of `A` is `ℤⁿ / rowspan A ≃ ℤ^(n−r) × ⨁ ℤ/dᵢ`. This is proved in Lean
   (`coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`), together with a computable checker (`Certificate.check`) and its
   soundness theorem (`Certificate.sound`), plus a sparse variant (`SparseCertificate.sound`) that scales to matrices of a few
   hundred rows. Unimodularity is certified by an integer right inverse, so nothing about OSCAR/Sage/Magma has to be trusted.
2. **`SNFCertBC`** — an executable model of the *combinatorial Burnside group* `BC_n(G)` of Tschinkel–Yang–Zhang
   ([arXiv:2112.12801](https://arxiv.org/abs/2112.12801)) for a finite group `G` given by an enumeration (`BCModel`), and computations
   *from that model*: `BC₂(S₃) ≅ ℤ/2`, `BC₂(S₄) ≅ (ℤ/2)³`, `BC₂(C₂×S₃) ≅ (ℤ/2)⁵ × ℤ/4`, and (R9) `BC₂(A₅) ≅ (ℤ/2)³` for `BCModel`, the executable model. `bridge_general` (`SNFCert/Roadmap/BridgeGeneral.lean`) proves, for every finite group and every `n`, that `BCModel n E` is isomorphic to the abstract quotient `FreeSym G n ⧸ relBC true` (symbols modulo the relations (C), (V), (B2), written without an enumeration); `SNFCert/AbstractExamples.lean` states the four results for that abstract group. What remains trusted is that those `REVIEW:` definitions read the paper correctly (see `TRUST.md`).
3. **`SNFCertScale` / `SNFCertResearch`** — research material: the Lean development of Theorem 5.2 (Möbius inversion, cross-checks), Lemma 5.1 and the block form of (5.2)
   (`Roadmap/Lemma51*.lean`, 22 Nov 2026), modular-representation certificates. Not part of the intended public surface.

## What is proved and what is trusted

* **Proved (kernel-checked, no `sorry`, no `native_decide`, axioms `propext, Classical.choice, Quot.sound` only):** the theorems above,
  the group computations for S₃, S₄, C₂×S₃, A₅ from the model (for D₅, D₇ the cokernel of Julia's Theorem-5.2 matrix is proved isomorphic to `BCModel` of the group table read from `data/crossmore/`, `SNFCert/Thm52CrossMore.lean`; for S₅, S₆ there are only sparse-certificate cokernel results, where the link from Julia's matrix to `BC_n(G)` is NOT proved), the equivalence between the
  computed model and a declarative form of the relations.
* **Proved since 22 Nov 2026 (Lemma 5.1, abstract level):** `lemma51`, `BCprime_strong` and `BC_strong` (`SNFCert/Roadmap/Lemma51*.lean`, 775 lines): for every finite group `G` and `n ≥ 1`, `BC_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`, the product over the classes `[H,Y]` that contain a symbol. `B_n(H)` is the *operational* one (relations (V), (D), (B) on non-zero entries: the one of the proof of Lemma 5.1 and of Julia's `bn_quotient`, not the literal (B) of §3 of the paper); the student approved this reading on 22 Nov 2026 (review packet R154–R156). Julia's block matrices are **not** identified with these quotients for any group.
* **Trusted:** the Lean kernel, Mathlib, and the *statements* (definitions of `Coker`, `toMat`, and, for `SNFCertBC`, the `REVIEW:`
  definitions that read the paper). **Not trusted:** Julia/OSCAR, Python, the exporters, the certificate file format.
* **Proved since B3–B6c:** completeness of the subgroup/character enumerations, and the general bridge between the abstract definition `FreeSym G n ⧸ relBC true` and `BCModel n E` for every `GroupEnum` (`SNFCert/Roadmap/BridgeGeneral.lean`; hence also independence of the enumeration order as an abstract isomorphism).
* **Open:** that the abstract definition faithfully reads the paper (the student approved the mathematical description of all 160 packet entries on 2 Dec 2026: see `docs/STATUS.md` §4; that is a human reading, not a proof); and, group by group, that Julia's
  block matrices present the quotients `B_n(H)/(C_{(H,Y)})` (done for no group; this is why S₅ and S₆ are "matrix only"). **Read [`TRUST.md`](TRUST.md) before relying on any theorem.**

The certificates of Julia's matrices have the following status (matrix dimensions are rows × columns):

| group | matrix | cokernel | link to `BCModel` |
|---|---|---|---|
| S₃ | 10×7 | ℤ/2 | `thm52_S3_iso_BCModel` |
| S₄ | 54×32 | (ℤ/2)³ | `thm52_S4_iso_BCModel` |
| C₂×S₃ | 59×42 | (ℤ/2)⁵×ℤ/4 | `thm52_C2S3_iso_BCModel` |
| A₅ | 45×26 | (ℤ/2)³ | `thm52_A5_iso_BCModel` |
| D₅ | 26×16 | (ℤ/2)² | `thm52_D5_iso_BCModel` |
| D₇ | 50×29 | (ℤ/2)²×ℤ/4 | `thm52_D7_iso_BCModel` |
| S₅ | 142×68 | (ℤ/2)⁶×ℤ/4 | matrix only |
| S₆ | 591×259 | (ℤ/2)³¹×(ℤ/4)³×ℤ/8 | matrix only |

The first three links are in `SNFCert/Roadmap/Thm52Cross.lean`; the next three are in
`SNFCert/Thm52CrossMore.lean` (D₅/D₇ use tables read from `data/crossmore/`). These compose separately computed
group isomorphisms; they do not establish a general Julia-matrix-to-model theorem. The model results transfer to the
abstract definition as `BC2_S3_abstract_general` (`SNFCert/Roadmap/BridgeGeneral.lean`), `BC2_S4_abstract`,
`BC2_C2S3_abstract`, and `BC2_A5_abstract` (`SNFCert/AbstractExamples.lean`), with corresponding BC′ corollaries.

Not proved: fidelity of the abstract definition to the paper (a human reading; approved by the student as a description, not proved); the identification of Julia's block matrices with
`B_n(H)/(C_{(H,Y)})` (Lemma 5.1 itself is proved in the abstract, see above); whether the relations with `k ≥ 3` of Kontsevich–Pestun–Tschinkel change
`B_n(H)` (open, unchecked); the general dihedral formula for `BC₂(D_p)`, the rest of §6, Proposition 6.2, (6.1), and the ring structure;
independence of matrices/certificates from enumeration order; uniqueness of invariant factors; identification of an
input table with the intended group; and identification of the modular Python matrix with `B_n(𝔽_p^r)`.
`DpCerts` certifies only the presentation `Q_p` for the nine primes listed in STATUS §3. Theorem 5.2 here means
BC ≅ BC′ plus the decomposition by classes, and Lemma 5.1 gives its strong block form in the abstract; "Theorem 5.2 complete" would still overclaim, because Julia's
matrices are not tied to those blocks. See STATUS §4 and TRUST §4.

## Use it from another Lean project

`lakefile.toml` of your project (Lean `v4.35.0`; Mathlib is pulled in transitively, pin it to the same tag):

```toml
[[require]]
name = "SNFCert"
git = "https://github.com/OWNER/REPO"   # TODO(student): final repository URL (the repository is currently private)
rev = "main"                              # TODO: replace by a release tag once one exists

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.35.0"
```

Depend on a *part* of the library by importing only its modules; `lake build SNFCertCore` (inside this repo) builds just the core and
never compiles the generated data files. `import SNFCert` imports everything (several minutes).

## Quick start (10 lines)

Certify the group of `A = diag(2, 3)` — no Julia, no files. Save as `Quick.lean` and run `lake env lean Quick.lean`:

```lean
import SNFCert.Checker
open SNFCert

def cert : Certificate 2 2 where
  A := toMat 2 2 [[2, 0], [0, 3]]
  U := 1
  V := 1
  D := toMat 2 2 [[2, 0], [0, 3]]
  Uinv := 1
  Vinv := 1

theorem cert_check : cert.check = true := by decide +kernel
#check cert.sound cert_check   -- Nonempty (Coker cert.A ≃+ (Fin _ → ℤ) × Π i, ZMod (torsion invariants).get i)
```

For real matrices, `scripts/export_snf*.py` turn an OSCAR/Sage certificate (`certs/*.txt`) into a generated Lean data file, and the
kernel checks it (`SNFCert/Instances.lean` shows `S3_group : Nonempty (Coker (toMat 10 7 Data.S3.A) ≃+ ZMod 2)`;
`SNFCert/BC/BC2S3.lean` shows the same group derived from the executable model `BCModel`, `BC2_S3` (the model is proved isomorphic to the abstract definition by `bridge_general`; that the abstract definition is a faithful reading of the paper is the part to review: see `TRUST.md` §4)).

## Layout

| library (`lakefile.toml`) | contents |
|---|---|
| `SNFCertCore` | `Core`, `Torsion`, `Checker`, `Sparse/*` — depends only on Mathlib |
| `SNFCertPres` | `Presentation`, `PresentedLattice` |
| `SNFCertBC` | `BC/*` (executable model `BCModel`, groups, staged-computation framework) |
| `SNFCertScale` | `Roadmap/*` (Theorem 5.2 development) |
| `SNFCertExamples` | `Instances*`, `SparseInstances`, generated `Data/*`, `BC/BC2*`, `BC/Stage/*` |
| `SNFCertResearch`, `SNFCertAudit` | `Modular/*`, `Spike/*`, `Toy`; `Axioms`, `NegativeTests*`, `BC/AuditC8*` |
| `SNFCert`, `SNFCertTests` | library and test aggregates: the two default targets of `lake build` |
| `SNFCertCrossMore`, `SNFCertDpCerts`, `SNFCertAbstractExamples` | further matrix/model links, `Q_p` certificates, abstract corollaries |

Details: [`docs/guide/library/README.md`](docs/guide/library/README.md).

## Build and check

```
bash scripts/cloud_bootstrap.sh     # elan + `lake exe cache get` + smoke build (idempotent)
lake build                          # whole project: ≈ 2 min warm; cold, measured 2 Dec 2026 on the author's Mac from a clean clone: cache 46 s + build ≈ 34 min (an earlier measurement on a 4-core cloud machine gave ≈ 6 min)
lake build SNFCertCore              # only the core
bash scripts/ci.sh                  # all 14 gates listed below
```

The exact gate names in `scripts/ci.sh` are:

1. `lake build`
2. `forbidden tokens`
3. `axioms gate`
4. `python suites`
5. `layer check`
6. `review packet coverage`
7. `third oracle (direct definition, Python)`
8. `data-file deps (static)`
9. `bc_auto producer/cache tests`
10. `target-axiom test`
11. `kernel-off test`
12. `downstream project`
13. `downstream gate negative test`
14. `lake data-file rebuild test`

The third oracle is `scripts/bc_direct_indep.py`: STATUS records agreement on 23/23 values through A₆;
`scripts/third_oracle_check.py` runs 11 cases in CI. This is evidence, not proof. The kernel-off test checks that the
commands refuse disabled kernel checking; the downstream gates test an external consumer and deliberate failure,
and the final gate checks rebuilding when data files change. GitHub Actions has a template in
`ci/github-actions-ci.yml`; the local entry point is `scripts/ci.sh`.

## Documentation

* Guides (Spanish, written for the course): [`docs/guide/lean/`](docs/guide/lean/README.md) (the Lean code and trust map),
  [`docs/guide/pipeline/`](docs/guide/pipeline/README.md) (Julia → certificate → Lean), [`docs/guide/research/`](docs/guide/research/README.md).
* Library design and decisions: [`docs/design/library.md`](docs/design/library.md), [`docs/design/decisions.md`](docs/design/decisions.md).
* Reports of each task and audit: [`docs/reports/`](docs/reports/); plan: `docs/PLAN.md`; decisions log: `NOTES.md`; spec of `BC_n(G)`: `docs/spec/bc_definition.md`.
* Trust base and open gaps: [`TRUST.md`](TRUST.md).

## AI assistance

Most proofs and tooling were written with AI assistance (Claude; audits, some edits of the review branch and part of the guided statement review with Codex) and are logged in `NOTES.md` (not audited commit by commit; 331 of 446 commits on `master` carry a Claude trailer, the commits of the review branch carry none). The statements are the student's to
review (`REVIEW:` docstrings): the approvals, with dates and scope, are in `docs/STATUS.md` §4 (the packet review is complete; the approvals concern what each statement says, not the Lean proofs). The course rewards understanding and verification, not brute-force autoformalization.

## License

MIT, see [`LICENSE`](LICENSE) (chosen by the student on 2026-11-05; decision D-L4 in `docs/design/decisions.md`). Whether the repository becomes
public is a separate decision that is still pending.
