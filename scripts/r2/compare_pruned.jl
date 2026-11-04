# R2: patch 0006 check.  baseline bc on the FULL structure  vs  patched bc on the PRUNED structure (dump made with NMIN=2 NMAX=3):
# totals and the multiset of non-zero summands (d, |Y|, value) must agree for n = 2, 3; and n = 1 must be refused.
include(joinpath(@__DIR__, "shim_nooscar.jl"))
base = load_burnside("/home/user/burnside-snf-lean/vendor/groups/bc/BurnsideC.jl"; modname=:LB)
patched = load_burnside("/tmp/claude-0/patched/v6.jl"; modname=:LP)
nonzero(B, r) = sort([(prod(s.d), s.Ysize, string(s.value)) for s in r.summands if !iszero(s.value)])
ok = 0; bad = 0
for nm in split(ARGS[1])
    full = load_structure(base, "/tmp/claude-0/dumps/$nm.txt"; name=nm)
    pr = load_structure(patched, "/tmp/claude-0/dumps_pruned/$nm.txt"; name=nm)
    for n in 2:3
        a = base.bc(full, n); b = patched.bc(pr, n)
        good = string(a.total) == string(b.total) && nonzero(base, a) == nonzero(patched, b)
        global ok += good; global bad += !good
        println(rpad(good ? "[ OK ]" : "[FAIL]", 8), rpad("$nm n=$n", 10), "classes [H,Y]: full ", a.npairs, " -> pruned ", b.npairs, "   ", first(string(b.total), 70))
    end
    refused = try; patched.bc(pr, 1); false; catch e; e isa ArgumentError; end
    global ok += refused; global bad += !refused
    println(rpad(refused ? "[ OK ]" : "[FAIL]", 8), rpad("$nm n=1", 10), "refused by range guard: ", refused)
end
println("passed: $ok failed: $bad")
