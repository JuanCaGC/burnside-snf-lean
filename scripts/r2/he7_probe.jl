include("/home/user/burnside-snf-lean/scripts/r2/shim_nooscar.jl")
B = load_burnside(ARGS[1]); st = load_structure(B, "/tmp/claude-0/dumps/He7.txt"; name="He7")
done = false
for h in st.hclasses, p in h.pairs
    done && break
    h.d == [7,7] || continue
    ctx = B.CharCtx(h.d)
    perms = Vector{Vector{Int}}([B.char_perm(ctx, B._intmat(M)) for M in p[:mats]])
    println("d=$(h.d) #perm-gens=$(length(perms)) closure=$(length(B.perm_closure(perms)))  stab=$(p[:stabsize])")
    t = @elapsed (G, info) = B.bn_quotient(h.d, 3, unique(perms))
    println("   info=$info   value=$G   total=$(round(t;digits=2)) s   in stub-SNF: $(round(B.SNFSTATS[];digits=2)) s"); B.SNFSTATS[] = 0.0; global done = true
end
