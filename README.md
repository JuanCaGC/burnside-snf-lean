# SNFCert — Lean 4 verification of Smith-normal-form certificates (and of combinatorial Burnside groups)

A Lean 4 + Mathlib library, started as a course project (NYU Courant, MATH-GA 2650) by Juan Camilo González C. and now packaged so that other
people can depend on it. **Status: pre-release (package version `0.1.0` in `lakefile.toml`), API not stable. License: MIT (see `LICENSE`).**

**Reviewing this project? Start with [`REVIEWING.md`](REVIEWING.md)** (what is claimed, how to verify it in a few minutes, what is generated,
what was written by AI, what is not proved). **Looking for something in the repository? See [`docs/README.md`](docs/README.md)** (a map of
every folder, and which documents are current and which are historical).

The canonical status sheet is [`docs/STATUS.md`](docs/STATUS.md); the trust base is [`TRUST.md`](TRUST.md). Their facts were checked against the
tree on 2 Dec 2026 (the local gate script `bash scripts/ci.sh` then had 14 gates and passed them at `a6182d0`); on 11 Dec 2026 `lake build` succeeded and all 15 gates (the 14 plus the certificate audit) passed on `987a5d1`, the tree that contains the final write-up; a cold build from a clean clone of `b8e5b8f` succeeded (≈ 34 min on the author's Mac; details in `REVIEWING.md` §3).

The paper convention is **arXiv v1 (December 2021), `H ≠ 1`, `n ≥ 1`**. Degree `n = 0` is out of scope (decision of the student, 28 Nov 2026),
and so is the trivial-stabilizer sector of the later PDFs identified above.

The later source texts are [Tschinkel, 3 May 2022](https://math.nyu.edu/~tschinke/papers/yuri/21bcn/bcn.pdf) and [Zhang, 15 January 2024](https://zhijiazhangz.github.io/bcn.pdf).
Their pp. 5–8 distinguish the full group from `BC_n(G)^nontriv` and give (B) with an equal-character case split. The model uses the nontrivial quotient.
The operational `RelB` agrees with that case-split presentation by a manual argument, not a Lean theorem. The literal single formula in arXiv v1 gives a different group for `C₃`, `n = 2` (`ℤ ⊕ ℤ/2` instead of `ℤ`); see the worked presentation in `paper/writeup.tex` and `scripts/bn_variants_check.py`.
This comparison does not claim that the full later PDFs were checked.

## What it is

1. **`SNFCertCore`** — for an integer matrix `A` and an *untrusted* certificate `U * A * V = D` (`U`, `V` unimodular, `D` diagonal),
   the group presented by the rows of `A` is `ℤⁿ / rowspan A ≃ ℤ^(n−r) × ⨁ ℤ/dᵢ`. This is proved in Lean
   (`coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`), together with a computable checker (`Certificate.check`) and its
   soundness theorem (`Certificate.sound`), plus a sparse variant (`SparseCertificate.sound`) that scales to matrices of a few
   hundred rows. Unimodularity is certified by an integer right inverse, so nothing about OSCAR/Sage/Magma has to be trusted.
2. **`SNFCertBC`** — an executable model `BCModel` of the *combinatorial Burnside group* `BC_n(G)` of Tschinkel–Yang–Zhang
   ([arXiv:2112.12801](https://arxiv.org/abs/2112.12801)) for a finite group `G` given by an enumeration (`GroupEnum`), and computations
   *from that model*: `BC₂(S₃) ≅ ℤ/2`, `BC₂(S₄) ≅ (ℤ/2)³`, `BC₂(C₂×S₃) ≅ (ℤ/2)⁵ × ℤ/4`, `BC₂(A₅) ≅ (ℤ/2)³`.
   `bridge_general` (`SNFCert/Roadmap/BridgeGeneral.lean`) proves, for every finite group given by an enumeration and every `n`, that
   `BCModel n E` is isomorphic to the abstract quotient `FreeSym G n ⧸ relBC true` (symbols modulo the relations (C), (V), (B2), written
   without an enumeration); `SNFCert/AbstractExamples.lean` states the four results for that abstract group.
   What remains trusted is that those `REVIEW:` definitions read the paper correctly (see `TRUST.md`).
3. **`SNFCertScale` / `SNFCertResearch`** — research material: the Lean development of Theorem 5.2 (Möbius inversion, cross-checks), Lemma 5.1
   and the block form of (5.2) (`SNFCert/Roadmap/Lemma51*.lean`), and modular-representation certificates. Not part of the intended public surface.

## What is proved and what is trusted

**Proved** (kernel-checked; no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound` only):

* the cokernel theorems, the checker and its soundness (item 1 above);
* the group computations for S₃, S₄, C₂×S₃, A₅ from the model, and the equivalence between the computed model and a declarative form of the relations;
* completeness of the subgroup and character enumerations, and the general bridge `bridge_general` between the abstract definition
  `FreeSym G n ⧸ relBC true` and `BCModel n E` for every `GroupEnum` (hence independence of the enumeration order, as an abstract isomorphism);
* **Lemma 5.1 at the abstract level** (`lemma51`, `BCprime_strong`, `BC_strong`, in `SNFCert/Roadmap/Lemma51*.lean`): for every finite group `G` and
  `n ≥ 1`, `BC_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`, the product over the classes `[H,Y]` that contain a symbol. Here `B_n(H)` is the *operational* one
  (relations (V), (D), (B) on non-zero entries: the one used in the proof of Lemma 5.1 and in Julia's `bn_quotient`, not the single-formula (B) of §3 of arXiv v1); the student approved this reading on 22 Nov 2026 (review packet entries R154–R156);
* certificates of Julia's matrices for eight groups (table below). For D₅ and D₇ the cokernel of Julia's Theorem-5.2 matrix is proved isomorphic to
  `BCModel` of the group table read from `data/crossmore/`; for S₅ and S₆ there are only sparse-certificate cokernel results, and the link from
  Julia's matrix to `BC_n(G)` is **not** proved.

**Trusted:** the Lean kernel, Mathlib, and the *statements*: the definitions of `Coker` and `toMat` and, for `SNFCertBC`, the `REVIEW:` definitions
that read the paper. **Not trusted:** Julia/OSCAR, Python, the exporters, the certificate file format.

**Read [`TRUST.md`](TRUST.md) before relying on any theorem.**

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

The first three links are in `SNFCert/Roadmap/Thm52Cross.lean`; the next three are in `SNFCert/Thm52CrossMore.lean` (D₅ and D₇ use tables read from
`data/crossmore/`). They compose separately computed group isomorphisms; they do not establish a general Julia-matrix-to-model theorem. The model
results transfer to the abstract definition as `BC2_S3_abstract_general` (`SNFCert/Roadmap/BridgeGeneral.lean`), `BC2_S4_abstract`,
`BC2_C2S3_abstract` and `BC2_A5_abstract` (`SNFCert/AbstractExamples.lean`), with corresponding `BC′` corollaries.

### Not proved

* Fidelity of the abstract definition to the paper. This is a human reading, approved by the student as a description of what each statement says
  (all 160 entries of the review packet, 2 Dec 2026); it is not a proof and not a review of the Lean proofs.
* For any group, that Julia's block matrices present the quotients `B_n(H)/(C_{(H,Y)})`. (Lemma 5.1 itself is proved in the abstract, see above.)
  So "Theorem 5.2 complete" would overclaim: Theorem 5.2 here means `BC ≅ BC′` plus the decomposition by classes.
* Whether the relations with `k ≥ 3` of Kontsevich–Pestun–Tschinkel change `B_n(H)` (open, unchecked).
* The general dihedral formula for `BC₂(D_p)`, the rest of §6, Proposition 6.2, (6.1), and the ring structure. `DpCerts` certifies only the
  presentation `Q_p`, for the nine primes `p = 5, 7, 11, 13, 17, 19, 23, 29, 31`.
* Independence of matrices and certificates from the enumeration order; uniqueness of invariant factors (`strict` proves the divisibility chain only);
  identification of an input table with the intended group; identification of the modular Python matrix with `B_n(𝔽_p^r)`.

The full lists are in `docs/STATUS.md` §4 and `TRUST.md` §4.

## Use it from another Lean project

`lakefile.toml` of your project (Lean `v4.35.0`; Mathlib is pulled in transitively, pin it to the same tag):

```toml
[[require]]
name = "SNFCert"
git = "https://github.com/JuanCaGC/burnside-snf-lean"
rev = "master"                # or pin a commit hash, for a reproducible build

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.35.0"
```

Depend on a *part* of the library by importing only its modules; `lake build SNFCertCore` (inside this repo) builds just the core and
never compiles the generated data files. `import SNFCert` imports everything (several minutes).

## Quick start

Certify the group of `A = diag(2, 3)` — no Julia, no files. Save as `Quick.lean` and run `lake env lean Quick.lean` from the repository root or from a project that
depends on `SNFCert` (it took 31 s on the author's machine):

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
kernel checks it. `SNFCert/Instances.lean` shows `S3_group : Nonempty (Coker (toMat 10 7 Data.S3.A) ≃+ ZMod 2)`;
`SNFCert/BC/BC2S3.lean` shows the same group derived from the executable model, `BC2_S3`. (The model is proved isomorphic to the abstract definition
by `bridge_general`; that the abstract definition is a faithful reading of the paper is the part to review, see `TRUST.md` §4.)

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

Details: [`docs/guide/library/README.md`](docs/guide/library/README.md). Outside the Lean library: `scripts/` (exporters, generators, the gate
script), `certs/` (certificates and group tables produced by Julia/Python), `data/` (group tables and numerical tables), `tests/`, `demo/`,
`experiments/` (scratch material, not built; see its `README.md`), `paper/` (the report).

## Build and check

```bash
bash scripts/cloud_bootstrap.sh     # installs elan if missing, runs `lake exe cache get`, smoke build (idempotent; despite the name it works on any Linux/macOS machine)
lake build                          # whole project; see the timings below
lake build SNFCertCore              # only the core
bash scripts/ci.sh                  # the 15 gates listed below
```

Timings: an incremental `lake build` takes a few minutes (199 s in the full gate run of 2 Dec 2026). A cold build from a clean clone, measured on 2 Dec 2026
on the author's Mac, took 46 s for `lake exe cache get` plus ≈ 34 min for `lake build` (swap in use, single run). An earlier measurement on a 4-core cloud
machine gave ≈ 6 min.

The gates in `scripts/ci.sh`, in order:

1. `lake build`
2. `forbidden tokens`
3. `axioms gate`
4. `python suites`
5. `certificate audit (independent, exact)`
6. `layer check`
7. `review packet coverage`
8. `third oracle (direct definition, Python)`
9. `data-file deps (static)`
10. `bc_auto producer/cache tests`
11. `target-axiom test`
12. `kernel-off test`
13. `downstream project`
14. `downstream gate negative test`
15. `lake data-file rebuild test`

The third oracle is `scripts/bc_direct_indep.py`: STATUS records agreement on 23 of 23 values through A₆, and `scripts/third_oracle_check.py`
runs 11 cases in the gates. This is evidence, not proof. The kernel-off test checks that the commands refuse disabled kernel checking; the
downstream gates test an external consumer and a deliberate failure; the last gate checks rebuilding when data files change. A GitHub Actions
template is in `ci/github-actions-ci.yml`; the local entry point is `scripts/ci.sh`.

## Documentation

* [`docs/README.md`](docs/README.md): the map of the documentation (start here).
* Current: [`REVIEWING.md`](REVIEWING.md), [`docs/STATUS.md`](docs/STATUS.md), [`TRUST.md`](TRUST.md), [`docs/spec/bc_definition.md`](docs/spec/bc_definition.md),
  [`docs/guide/library/README.md`](docs/guide/library/README.md).
* The Spanish guides written for the course are in [`docs/guide/`](docs/guide/lean/README.md); the decision log is [`NOTES.md`](NOTES.md); the reports of each
  task and audit (historical) are in [`docs/reports/`](docs/reports/).

## AI assistance

Most proofs and tooling were written with AI assistance (Claude; audits, some edits and part of the guided review of the statements with Codex),
and are logged in `NOTES.md`. Git trailers and the git author field do not measure authorship; the contribution record has not been audited commit by commit.

The statements are the student's to review (`REVIEW:` docstrings): the approvals, with dates and scope, are in `docs/STATUS.md` §4. The packet review is
complete; the approvals concern what each statement says, not the Lean proofs. The course rewards understanding and verification, not brute-force
autoformalization.

## License

MIT, see [`LICENSE`](LICENSE) (chosen by the student on 2026-11-05; decision D-L4 in `docs/design/decisions.md`).
