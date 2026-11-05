# Proposed patches for `JuanCaGC/combinatorial-burnside-groups` @ `055d1b5` (task R2)

These are **proposals**; nothing was pushed to the student's repository. Apply in order from the root of that
repository, e.g. `git apply --check ../burnside-snf-lean/docs/patches/julia/0001-*.diff && git apply ...`.
Each diff is against the previous one (stack 0001 → 0006). All six were checked to apply cleanly in sequence to a
pristine copy of `bc/` at `055d1b5`.

| # | file(s) | what | claimed effect | status |
|---|---|---|---|---|
| 0001 | `BurnsideC.jl` | `bc` passes the *generators* of the permutation group to `bn_quotient` (closure only used as cache key) | fewer (C) rows: ×(|A|−1) → ×(#gens) | MEASURED in harness |
| 0002 | `BurnsideC.jl` | orbit reduction: union-find on columns replaces the (C) rows | columns and rows ÷ ≈|A| | MEASURED in harness; PROVED equivalent (see report §4) |
| 0003 | `BurnsideC.jl` | Frattini-quotient test instead of BFS in the generation filter; packed integer keys | constant-factor | MEASURED in harness (small gain); equivalence of the test checked on 398 248 multisets |
| 0004 | `BurnsideC.jl` | `cokernel_group`: drop duplicate residual rows before the dense Smith form | He₇ n=3: residual 22 505×37 → 2 050×36 | MEASURED in harness |
| 0005 | `BurnsideC.jl` | checked `Int` arithmetic in the elimination | safety only | MEASURED (no overflow seen); overhead below noise |
| 0006 | `BurnsideC.jl`, `bc_structure.g` | GAP side: skip classes `H` with B_n(H)=0 for the whole requested range of n before the expensive GAP calls; `bc_structure(G; nmin, nmax)`; range guard in `bc` | S₉ GAP part 171 s → 36 s (n=2) | GAP part MEASURED with real GAP; Julia plumbing exercised only through a text dump |

**How they were tested.** OSCAR could not be installed in the container (blocked hosts, see the report §2). The
Julia code was therefore run *without* OSCAR by `scripts/r2/shim_nooscar.jl`, which replaces `using Oscar` by a
stub (own dense Smith form instead of Nemo, no `GAP.jl`); GAP structure data come from real GAP via
`scripts/r2/dump_bcstructure.g` (which calls the student's unmodified `BCStructure`). Hence:

* the Julia logic (`bc`, `bn_quotient`, `cokernel_group`) **was executed and compared** with the baseline on 104
  `(group, n, extra_vanishing)` cases, comparing the total and every per-`[H,Y]` summand
  (`scripts/r2/compare_all.jl`, 11 888 summand comparisons, 0 differences);
* the Nemo `snf` call, `GAP.jl` conversion (`gap_to_julia`) and the new keyword arguments of `bc_structure`
  **were not run**: **UNTESTED** with real OSCAR. Please run `julia --project=. validate.jl` and
  `validate.jl crosscheck` after applying (they must still print `failed: 0`).
* The timings are for the harness (stub Smith form), so absolute numbers are not comparable with the student's
  Mac/Nemo numbers; the *ratios* of the non-Smith parts are meaningful.
