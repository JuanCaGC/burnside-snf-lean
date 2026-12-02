# experiments/ — scratch and probe material, NOT part of the library

Nothing in this directory is imported by `SNFCert.lean`, and `lake build` at the repository root does not build it. It is kept as evidence of what was tried;
the report of each task in [`docs/reports/`](../docs/reports/) says what the experiment was for. Do not look here for the project's results (see [`REVIEWING.md`](../REVIEWING.md)).

| directory | what it holds | built or run by | caution |
|---|---|---|---|
| `L2/` | `OracleSpike.lean`, a group table and logs of runs (oracle / cache / isolated-Lake spikes) | nothing | logs only prove that something ran at the time |
| `L5/` | group tables, certificates and logs of command experiments (`A4`, `C2xS3`, `C3`, `D5`, …) | nothing | inputs and outputs, no theorem |
| `R1/` | `DedupBench.lean`, `MulBench.lean`: performance benchmarks of kernel computations (report `docs/reports/R1_lean_perf.md`) | nothing | timings are single runs |
| `R4/` | `RoadmapSkeleton.lean`: a planning skeleton of the Theorem 5.2 roadmap | nothing | **contains `sorry` on purpose**; superseded by `SNFCert/Roadmap/` (proved) |
| `R5/` | Python scripts and outputs of numerical exploration (open problems of the paper) | nothing | numerical evidence, not proofs |
| `R8/` | a failed attempt at the modular instance `(p,r,n,l)=(3,2,3,3)` as whole-module Lean files: recursion-depth error without an option, no result in 900 s with it (see its own `README.md`) | nothing | **not a proof**; the kernel-checked modular instances are `(2,2,2)` and `(3,2,2)` |
| `hexprobe/` | a scratch Lake project that probes the Lean FRO's unreleased `hex` Smith libraries (report `docs/reports/C3_hex_probe.md`); its `.lake/` and vendored code are git-ignored | nothing | not reproducible from this repository alone (needs the vendored `hex-dev` checkout) |
| `downstream/` | an external-consumer project that depends on `SNFCert` (see its own `README.md`) | **CI gates 12 and 13** (`bash scripts/ci.sh`) | this one *is* exercised, on purpose |
