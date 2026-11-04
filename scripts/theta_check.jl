# Does the Theta_2 term (paper (4.2)) of the DIRECT definition agree with Theorem 5.2?  Audit finding F1 of task C8:
# the cokernels of the spec table do not see the sign of Theta_2; C3xC3 and C2xC4 do.  Julia's `bc` (Theorem 5.2,
# validated against the paper's printed values) never uses Theta_2, so `bc_direct == bc` on these groups tests it.
# READ-ONLY use of ~/Groups/bc.
#   julia --project=/Users/juancagc/Groups/bc scripts/theta_check.jl
include("/Users/juancagc/Groups/bc/BurnsideC.jl")
using .BurnsideC, Oscar
const B = BurnsideC
groups = [("C3xC3", () -> abelian_group(PermGroup, [3, 3])),
          ("C2xC4", () -> abelian_group(PermGroup, [2, 4])),
          ("C2xC2", () -> abelian_group(PermGroup, [2, 2])),
          ("C2xC6", () -> abelian_group(PermGroup, [2, 6]))]
for (name, mk) in groups, n in (2, 3)
    G = mk()
    st = B.bc_structure(G; name=name)
    t52 = B.bc(st, n).total
    G0, info = B.bc_direct(G, n)
    println(rpad("$name n=$n", 12), " |G|=", order(G), "  Thm 5.2: ", t52, "   direct: ", G0, "   symbols=", info.ngens, "   ", t52 == G0 ? "AGREE" : "DISAGREE")
end
