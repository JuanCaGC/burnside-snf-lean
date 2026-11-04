# R2: strongest equivalence test: for every (dump, n) and for extra_vanishing in (false, true) compare BASELINE (055d1b5) with a patched
# BurnsideC.jl on the TOTAL and on EVERY per-[H,Y] summand value (same structure file for both).   usage: julia compare_all.jl patched.jl "S6:1,2,3 ..."
include(joinpath(@__DIR__, "shim_nooscar.jl"))
base = load_burnside("/home/user/burnside-snf-lean/vendor/groups/bc/BurnsideC.jl"; modname=:LB)
pat = load_burnside(ARGS[1]; modname=:LP)
ok = 0; bad = 0; ncmp = 0
for c in split(ARGS[2])
    nm, ns = split(c, ":")
    sb = load_structure(base, "/tmp/claude-0/dumps/$nm.txt"; name=nm); sp = load_structure(pat, "/tmp/claude-0/dumps/$nm.txt"; name=nm)
    for n in parse.(Int, split(ns, ",")), ev in (false, true)
        ev && (sb.hclasses |> length) > 80 && continue         # (4.3) variant only on small groups (2^|nonzero| masks per generator)
        ev && n > 3 && continue
        t1 = @elapsed a = base.bc(sb, n; extra_vanishing=ev)
        t2 = @elapsed b = pat.bc(sp, n; extra_vanishing=ev)
        good = string(a.total) == string(b.total) && length(a.summands) == length(b.summands) &&
               all(string(x.value) == string(y.value) && x.autsize == y.autsize for (x, y) in zip(a.summands, b.summands))
        global ok += good; global bad += !good; global ncmp += length(a.summands)
        println(rpad(good ? "[ OK ]" : "[FAIL]", 8), rpad("$nm n=$n ev=$ev", 18), rpad(length(a.summands), 5), "summands   base ", rpad(round(t1; digits=2), 7), " s   patched ", round(t2; digits=2), " s")
        flush(stdout)
    end
end
println("identical: $ok   different: $bad   (per-summand comparisons: $ncmp)")
