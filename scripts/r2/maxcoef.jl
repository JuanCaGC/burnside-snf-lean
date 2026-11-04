# R2: is Int overflow in cokernel_group's unit-pivot elimination a real risk?  Runs the instrumented variant (records the largest
# |coefficient| ever created) over many (group, n) and prints the maximum.   usage: julia maxcoef.jl DUMPDIR BurnsideC_instrumented.jl "S8:2,3,4 ..."
include(joinpath(@__DIR__, "shim_nooscar.jl"))
B = load_burnside(ARGS[2])
for c in split(ARGS[3])
    nm, ns = split(c, ":")
    st = load_structure(B, joinpath(ARGS[1], nm * ".txt"); name=nm)
    for n in parse.(Int, split(ns, ","))
        B.MAXCOEF[] = 0
        r = B.bc(st, n)
        println(rpad("$nm n=$n", 10), "max |coef| created by elimination: ", rpad(B.MAXCOEF[], 6), " (Int64 limit 9.2e18)")
    end
end
