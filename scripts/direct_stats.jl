# Sizes (symbols, relations) and result of the DIRECT definition `bc_direct` (relations (C),(V),(B2)
# with the Theta_2 term) for small groups: the numbers a Lean model of BC_n(G) must reproduce.
# READ-ONLY use of ~/Groups/bc.
#   julia --project=/Users/juancagc/Groups/bc scripts/direct_stats.jl
include("/Users/juancagc/Groups/bc/BurnsideC.jl")
using .BurnsideC, Oscar
const B = BurnsideC
function c2s3()
    S = symmetric_group(6)
    sub(S, [cperm(S, [1,2,3,4,5,6]), cperm(S, [1,6], [2,5], [3,4])])[1]
end
cases = [("C3", () -> cyclic_group(PermGroup, 3), [2, 3]),
         ("C4", () -> cyclic_group(PermGroup, 4), [2]),
         ("S3", () -> symmetric_group(3), [2, 3]),
         ("D5", () -> dihedral_group(PermGroup, 10), [2]),
         ("S4", () -> symmetric_group(4), [2]),
         ("C2xS3", c2s3, [2])]
for (name, mk, ns) in cases, n in ns
    t = @elapsed (G0, info) = B.bc_direct(mk(), n)
    println(rpad("$name n=$n", 12), " symbols=", info.ngens, " relations=", info.nrels, " BC = ", G0, "  (", round(t; digits=1), " s)")
end
