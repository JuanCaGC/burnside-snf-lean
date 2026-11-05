# R2: statistical profile of bc() (Julia stdlib Profile).  usage: julia prof_bc.jl DUMP NAME n BurnsideC.jl
include(joinpath(@__DIR__, "shim_nooscar.jl"))
using Profile
B = load_burnside(ARGS[4]); st = load_structure(B, ARGS[1]; name=ARGS[2]); n = parse(Int, ARGS[3])
B.bc(st, n)
Profile.clear(); Profile.init(n=10^7, delay=0.001)
@profile B.bc(st, n)
io = IOBuffer(); Profile.print(io; format=:flat, sortedby=:count, mincount=5, noisefloor=2.0, maxdepth=40); s = String(take!(io))
lines = split(s, "\n")
println(join(vcat(lines[1:2], last(lines, 32)), "\n"))
