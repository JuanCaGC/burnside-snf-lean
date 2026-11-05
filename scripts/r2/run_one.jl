# R2: one cold bc() run of a BurnsideC.jl variant on one dump (for peak-RSS measurement with /usr/bin/time -v).  usage: julia run_one.jl X.jl DUMP NAME n
include(joinpath(@__DIR__, "shim_nooscar.jl"))
B = load_burnside(ARGS[1]); st = load_structure(B, ARGS[2]; name=ARGS[3])
t = @elapsed r = B.bc(st, parse(Int, ARGS[4]))
println(ARGS[3], " n=", ARGS[4], "  ", first(string(r.total), 50), "   bc() wall (incl. JIT) ", round(t; digits=2), " s   stub-SNF ", round(B.SNFSTATS[]; digits=2), " s")
