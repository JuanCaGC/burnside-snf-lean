# R2: generates_all (BFS, student) vs generates_fast (patch 0003) -- NOTE: needs the patched file with FrattiniTest; set path below to a copy with patches 0001-0003 applied.
include("/home/user/burnside-snf-lean/scripts/r2/shim_nooscar.jl")
B = load_burnside("/home/user/burnside-snf-lean/PATCHED_BurnsideC_with_0003.jl")
bad = 0; tot = 0
for d in ([2],[3],[4],[6],[9],[2,2],[2,4],[4,4],[2,3],[2,6],[3,3],[6,6],[2,3,3],[5,5],[2,2,2],[2,2,2,2],[3,9],[2,2,3],[4,2,3],[12],[2,12],[8,2],[7,7],[2,2,2,3,3])
    ctx = B.CharCtx(d); ft = B.FrattiniTest(ctx)
    for n in 1:5
        ctx.m^n > 4_000_000 && continue
        for ms in B.multisets(ctx.m, n)
            global tot += 1
            a = B.generates_all(ctx, ms); b = B.generates_fast(ft, ms)
            a != b && (global bad += 1; bad < 5 && println("MISMATCH d=$d ms=$ms bfs=$a fast=$b"))
        end
    end
end
println("generates_all vs generates_fast: $tot multisets compared, $bad mismatches")
