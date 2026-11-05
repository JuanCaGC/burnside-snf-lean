# R2: warm benchmark of bc() for several BurnsideC.jl variants on the same GAP dumps.
# usage: julia bench_bc.jl DUMPDIR "name:n,n name:n" file1.jl [file2.jl ...]
# For each (dump,n) and variant: warm-up run, then timed run; prints total seconds, seconds in the stub dense-SNF, and the result.
# Results of all variants must be identical (checked against the first file given).
include(joinpath(@__DIR__, "shim_nooscar.jl"))
dumpdir = ARGS[1]
cases = [(split(c, ":")[1], parse.(Int, split(split(c, ":")[2], ","))) for c in split(ARGS[2])]
files = ARGS[3:end]
mods = [load_burnside(f; modname=Symbol("L$i")) for (i, f) in enumerate(files)]
for (nm, ns) in cases, n in ns
    base = nothing
    for (f, B) in zip(files, mods)
        st = load_structure(B, joinpath(dumpdir, nm * ".txt"); name=nm)
        B.bc(st, n)                                    # warm-up (compiles) -- skipped if too heavy? no: run anyway
        B.SNFSTATS[] = 0.0
        GC.gc()
        t = @elapsed r = B.bc(st, n)
        snf = B.SNFSTATS[]
        same = base === nothing ? "(reference)" : (string(r.total) == base ? "same result" : "DIFFERENT RESULT !!!")
        base === nothing && (base = string(r.total))
        println(rpad("$nm n=$n", 10), rpad(basename(dirname(f)) * "/" * basename(f), 22), "total ", rpad(round(t; digits=3), 8),
                " s   of which stub-SNF ", rpad(round(snf; digits=3), 8), " s   ", same, "   ", first(string(r.total), 60))
        flush(stdout)
    end
end
