# Task R2 — review the Julia/OSCAR implementation and look for speed-ups and risks

Read first: `CLAUDE.md`, `tasks/R0_common.md`, `docs/spec/bc_definition.md`, `docs/paper_notes/04_el_codigo.md` (the student's guide to the code),
`scripts/gen_cert.jl`, `scripts/direct_stats.jl`, `scripts/theta_check.jl`.

## Subject
`https://github.com/JuanCaGC/combinatorial-burnside-groups` at commit `055d1b5`: `bc/BurnsideC.jl` (Theorem 5.2 pipeline `bc`, direct definition
`bc_direct`, `certify_snf`, `cokernel_group`, character machinery), `bc/bc_structure.g` and `bc_structure_tom.g` (GAP side), `bc/validate.jl`,
`bc/scaling.jl`, `bc/scaling_log.txt`, `bc/REPORT.md` (timings, what limits S₈, S₉). Clone it into `vendor/groups`; **read-only**.

## Steps
1. **Static review.** Read `BurnsideC.jl` in full. For each of: `multisets`, `generates_all`, `CharCtx`, `char_perm`, `perm_closure`, `bn_quotient`, `bc`, `bc_direct`,
   `cokernel_group`, `certify_snf`: state the algorithm, its complexity in terms of |H|, n and the number of [H,Y] classes, and its suspected bottleneck. List
   correctness risks (silent failure modes, `Dict` keyed by sorted vectors, off-by-one in the 0/1-based character index, integer overflow in `Int`, the `perm_closure === nothing` branch, …).
2. **Can you run it?** Try to install Julia (juliaup or the official tarball) and OSCAR in the container within a 45-minute time-box (the network policy may block parts of it; if a
   host is blocked, report it and do not work around). If it runs: profile `validate.jl` (quick tier) and `scaling.jl` with `@profile`/`@time`, produce a table of where the time goes
   (GAP calls, enumeration, elimination), and measure the effect of each optimisation you propose. If it does not run: say exactly why and continue with static analysis and, where possible,
   micro-benchmarks of the algorithms re-implemented in Python (`scripts/audit_bc_py.py` is a brute-force reference).
3. **Optimisation proposals**, ranked by (gain × confidence) / risk, e.g.: avoiding the full enumeration of multisets (generate only generating tuples / use the orbit structure), caching per `H` type
   (already partly done in `bc`), sparse elimination with unit-pivot preference before Nemo's SNF, fraction-free tricks, using the `Θ₂`-free `BC′` decomposition, parallelism over [H,Y] classes, memory
   behaviour at S₉/S₁₀, replacing `Dict{Vector{Int},Int}` by packed integer keys. For each: expected gain, how to verify it does not change results (which tests in `validate.jl`).
4. **Patches.** Implement the best 2–4 as `.diff` files in `docs/patches/julia/` against `055d1b5`. If Julia runs: show `validate.jl` still passes and report timings before/after. If not: label them UNTESTED.
5. **Cross-check with the Lean side.** Is there any behaviour of the Julia code that the Lean model (`SNFCert/BC/Model.lean`) or the Python audit would not reproduce (e.g., (C) only for generators vs all `g`)? List them.

## Deliverables
`docs/reports/R2_julia_review.md` + `docs/patches/julia/*.diff` + (optional) benchmark scripts under `scripts/`.

## Time-box
≈ 4 h.
