# SNFCert — Lean 4 verification of Smith-normal-form certificates (and of combinatorial Burnside groups)

A Lean 4 + Mathlib library, started as a course project (NYU Courant, MATH-GA 2650) by Juan Camilo González C. and now being
packaged so that other people can depend on it. **Status: pre-release (`v0.0`), API not stable. License: MIT (see `LICENSE`).**

## What it is

1. **`SNFCertCore`** — for an integer matrix `A` and an *untrusted* certificate `U * A * V = D` (`U`, `V` unimodular, `D` diagonal),
   the group presented by the rows of `A` is `ℤⁿ / rowspan A ≃ ℤ^(n−r) × ⨁ ℤ/dᵢ`. This is proved in Lean
   (`coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`), together with a computable checker (`Certificate.check`) and its
   soundness theorem (`Certificate.sound`), plus a sparse variant (`SparseCertificate.sound`) that scales to matrices of a few
   hundred rows. Unimodularity is certified by an integer right inverse, so nothing about OSCAR/Sage/Magma has to be trusted.
2. **`SNFCertBC`** — a Lean definition of the *combinatorial Burnside group* `BC_n(G)` of Tschinkel–Yang–Zhang
   ([arXiv:2112.12801](https://arxiv.org/abs/2112.12801)) for a finite group `G` given by an enumeration (`BCModel`), and computations
   *from that definition*: `BC₂(S₃) ≅ ℤ/2`, `BC₂(S₄) ≅ (ℤ/2)³`, `BC₂(C₂×S₃) ≅ (ℤ/2)⁵ × ℤ/4`, and (R9) `BC₂(A₅) ≅ (ℤ/2)³` for `BCModel`, the executable model. `bridge_general` (`SNFCert/Roadmap/BridgeGeneral.lean`) proves, for every finite group and every `n`, that `BCModel n E` is isomorphic to the abstract quotient `FreeSym G n ⧸ relBC true` (symbols modulo the relations (C), (V), (B2), written without an enumeration); `SNFCert/AbstractExamples.lean` states the four results for that abstract group. What remains trusted is that those `REVIEW:` definitions read the paper correctly (see `TRUST.md`).
3. **`SNFCertScale` / `SNFCertResearch`** — research material: the Lean development of Theorem 5.2 (Möbius inversion, cross-checks),
   modular-representation certificates. Not part of the intended public surface.

## What is proved and what is trusted

* **Proved (kernel-checked, no `sorry`, no `native_decide`, axioms `propext, Classical.choice, Quot.sound` only):** the theorems above,
  the group computations for S₃, S₄, C₂×S₃, A₅ from the model (for D₅, D₇ the cokernel of Julia's Theorem-5.2 matrix is proved isomorphic to `BCModel` of the group table read from `data/crossmore/`, `SNFCert/Thm52CrossMore.lean`; for S₅, S₆ there are only sparse-certificate cokernel results, where the link from Julia's matrix to `BC_n(G)` is NOT proved), the equivalence between the
  computed model and a declarative form of the relations.
* **Trusted:** the Lean kernel, Mathlib, and the *statements* (definitions of `Coker`, `toMat`, and, for `SNFCertBC`, the `REVIEW:`
  definitions that read the paper). **Not trusted:** Julia/OSCAR, Python, the exporters, the certificate file format.
* **Proved since B3–B6c:** completeness of the subgroup/character enumerations, and the general bridge between the paper's abstract `BC_n(G)` (R7) and `BCModel n E` for every `GroupEnum` (`Roadmap/BridgeGeneral.lean`; hence also independence of the enumeration order as an abstract isomorphism).
* **Open:** that R7's formalisation of the paper is faithful (student review), and the bridge from the
  Theorem 5.2 *matrices* of large groups to `BCModel` (the abstract side is now connected). **Read [`TRUST.md`](TRUST.md) before relying on any theorem.**

## Use it from another Lean project

`lakefile.toml` of your project (Lean `v4.35.0`; Mathlib is pulled in transitively, pin it to the same tag):

```toml
[[require]]
name = "SNFCert"
git = "https://github.com/OWNER/REPO"   # TODO(student): final repository URL (the repo is not public yet)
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
| `SNFCertBC` | `BC/*` (definition of `BC_n(G)`, groups, staged-computation framework) |
| `SNFCertScale` | `Roadmap/*` (Theorem 5.2 development) |
| `SNFCertExamples` | `Instances*`, `SparseInstances`, generated `Data/*`, `BC/BC2*`, `BC/Stage/*` |
| `SNFCertResearch`, `SNFCertAudit` | `Modular/*`, `Spike/*`, `Toy`; `Axioms`, `NegativeTests*`, `BC/AuditC8*` |
| `SNFCert` | aggregate: `lake build` builds exactly this |

Details: [`docs/guide/library/README.md`](docs/guide/library/README.md).

## Build and check

```
bash scripts/cloud_bootstrap.sh     # elan + `lake exe cache get` + smoke build (idempotent)
lake build                          # whole project, ≈ 2 min warm / ≈ 6 min cold on 4 cores, ≈ 4 GB RAM
lake build SNFCertCore              # only the core
bash scripts/ci.sh                  # all gates: build, forbidden tokens, axioms gate, Python suites, layer check
```

## Documentation

* Guides (Spanish, written for the course): [`docs/guide/lean/`](docs/guide/lean/README.md) (the Lean code and trust map),
  [`docs/guide/pipeline/`](docs/guide/pipeline/README.md) (Julia → certificate → Lean), [`docs/guide/research/`](docs/guide/research/README.md).
* Library design and decisions: [`docs/design/library.md`](docs/design/library.md), [`docs/design/decisions.md`](docs/design/decisions.md).
* Reports of each task and audit: [`docs/reports/`](docs/reports/); plan: `docs/PLAN.md`; decisions log: `NOTES.md`; spec of `BC_n(G)`: `docs/spec/bc_definition.md`.
* Trust base and open gaps: [`TRUST.md`](TRUST.md).

## AI assistance

Most proofs and tooling were written with AI assistance (Claude) and are logged in `NOTES.md`. The statements are the student's to
review (`REVIEW:` docstrings); the course rewards understanding and verification, not brute-force autoformalization.

## License

MIT, see [`LICENSE`](LICENSE) (chosen by the student on 2026-11-05; decision D-L4 in `docs/design/decisions.md`). Whether the repository becomes
public is a separate decision that is still pending.
