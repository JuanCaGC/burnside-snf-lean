include("/home/user/burnside-snf-lean/scripts/r2/shim_nooscar.jl")
B = load_burnside("/tmp/claude-0/patched/v6.jl"); st = load_structure(B, "/tmp/claude-0/dumps/He11.txt"; name="He11")
Core.eval(B, :(snf(M::Matrix{BigInt}) = error("RESIDUAL DENSE MATRIX SIZE $(size(M))  (would be built as BigInt: $(prod(size(M))*8÷10^6) MB of pointers)")))
for h in st.hclasses, p in h.pairs
    h.d == [11,11] || continue
    ctx = B.CharCtx(h.d)
    perms = Vector{Vector{Int}}([B.char_perm(ctx, B._intmat(M)) for M in p[:mats]])
    t = @elapsed try
        B.bn_quotient(h.d, 3, unique(perms))
    catch e
        println(sprint(showerror, e)[1:120])
    end
    println("time until stop: ", round(t; digits=1), " s   GC live MB: ", Base.gc_live_bytes() ÷ 10^6)
    break
end
