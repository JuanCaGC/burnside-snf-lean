# R2: where does the Julia-side time go?  Per distinct (d, perm-group) key: |H^|, #generators, #relation rows, max |coef| after
# elimination is not exposed, so we report: time to build presentation (enumeration + rows), time of cokernel_group (unit-pivot
# elimination + dense Smith), residual dense size.   usage: julia phase_profile.jl DUMP.txt NAME n [BurnsideC.jl]
include(joinpath(@__DIR__, "shim_nooscar.jl"))
dump, name, n = ARGS[1], ARGS[2], parse(Int, ARGS[3])
B = load_burnside(length(ARGS) >= 4 ? ARGS[4] : "/home/user/burnside-snf-lean/vendor/groups/bc/BurnsideC.jl")
st = load_structure(B, dump; name=name)
seen = Set{Any}()
rowsout = []
tot_pres = 0.0; tot_cok = 0.0
for h in st.hclasses
    ctx = B.CharCtx(h.d)
    B.min_generators(h.d) > n && continue
    for p in h.pairs
        perms = Vector{Vector{Int}}([B.char_perm(ctx, B._intmat(M)) for M in p[:mats]])
        cl = B.perm_closure(perms)
        key = (h.d, cl === nothing ? sort(perms) : cl)
        key in seen && continue
        push!(seen, key)
        use = cl === nothing ? perms : cl
        t1 = @elapsed (rows, ncols) = B.bn_quotient(h.d, n, use; return_presentation=true)
        nrows = length(rows)
        t2 = @elapsed (G, sz) = B.cokernel_group(rows, ncols)
        global tot_pres += t1; global tot_cok += t2
        push!(rowsout, (t1 + t2, h.d, ctx.m, length(use), ncols, nrows, round(t1; digits=3), round(t2; digits=3), sz, string(G)))
    end
end
sort!(rowsout; rev=true, by=first)
println("== $name n=$n  distinct (d,A) keys: $(length(rowsout))   presentation: $(round(tot_pres;digits=2)) s   cokernel_group: $(round(tot_cok;digits=2)) s")
println("   top keys by time:  total_s | d | |H^| | |A| | gens | rows | t_pres | t_coker | residual | value")
for r in rowsout[1:min(6, end)]
    println("   ", join(r, " | "))
end
