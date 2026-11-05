include(joinpath(@__DIR__, "shim_nooscar.jl"))
B = load_burnside(get(ENV, "BC_JL", "/home/user/burnside-snf-lean/vendor/groups/bc/BurnsideC.jl"))
st = load_structure(B, ARGS[1]; name=ARGS[2])
for n in parse.(Int, ARGS[3:end])
    r = B.bc(st, n)
    println(ARGS[2], " n=", n, "  ", r.total, "   (", round(r.seconds; digits=3), " s, ", r.npairs, " classes)")
end
