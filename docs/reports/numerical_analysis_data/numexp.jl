# Numerical-analysis instrumentation of cokernel_group (copy of the code in BurnsideC.jl, same logic + counters)
include(joinpath(ENV["BC_DIR"], "BurnsideC.jl"))
using .BurnsideC, Oscar, Printf
const BC = BurnsideC
const STATS = NamedTuple[]
const LABEL = Ref("")
Core.eval(BC, quote
function cokernel_group(rows::Vector{Row}, ncols::Int)
    t0 = time()
    nnz0 = sum(length, rows; init=0); maxrow0 = maximum(length, rows; init=0)
    maxabs0 = maximum((abs(v) for r in rows for v in values(r)); init=0)
    maxabs = maxabs0; skipped = 0; peakrow = maxrow0
    colrows = Dict{Int,Set{Int}}()
    for (r, row) in enumerate(rows), c in keys(row)
        push!(get!(colrows, c, Set{Int}()), r)
    end
    alive = trues(length(rows)); updates = Tuple{Int,Int}[]; neliminated = 0; changed = true
    while changed
        changed = false
        for r in sortperm(length.(rows))
            alive[r] || continue
            row = rows[r]
            if isempty(row); alive[r] = false; continue; end
            best = 0; bestcnt = typemax(Int)
            for (c, v) in row
                if abs(v) == 1
                    cnt = length(colrows[c]); if cnt < bestcnt; best = c; bestcnt = cnt; end
                end
            end
            best == 0 && continue
            c = best; ε = row[c]; complete = true
            for r2 in collect(colrows[c])
                r2 == r && continue
                row2 = rows[r2]; empty!(updates); fits = true
                for (k, v) in row
                    f, o1 = Base.Checked.mul_with_overflow(row2[c], ε)
                    t, o2 = Base.Checked.mul_with_overflow(f, v)
                    nv, o3 = Base.Checked.sub_with_overflow(get(row2, k, 0), t)
                    if o1 || o2 || o3; fits = false; break; end
                    push!(updates, (k, nv))
                end
                if !fits; complete = false; skipped += 1; continue; end
                for (k, nv) in updates
                    if nv == 0
                        if haskey(row2, k); delete!(row2, k); delete!(colrows[k], r2); end
                    else
                        if !haskey(row2, k); push!(colrows[k], r2); end
                        row2[k] = nv; maxabs = max(maxabs, abs(nv))
                    end
                end
                peakrow = max(peakrow, length(row2))
            end
            complete || continue
            for k in keys(row); delete!(colrows[k], r); end
            alive[r] = false; neliminated += 1; changed = true
        end
    end
    tel = time() - t0
    liverows = [rows[r] for r in eachindex(rows) if alive[r] && !isempty(rows[r])]
    cols = sort!(unique!(reduce(vcat, (collect(keys(r)) for r in liverows); init=Int[])))
    ncols_left = ncols - neliminated
    if isempty(liverows)
        push!(Main.STATS, (label=Main.LABEL[], ngens=ncols, nrels=length(rows), nnz0=nnz0, maxrow0=maxrow0, maxabs0=maxabs0, elim=neliminated,
            peakrow=peakrow, maxabs=maxabs, skipped=skipped, dr=0, dc=0, dmaxabs=0, snfmax=0, tel=tel, tsnf=0.0, check=true))
        return AbGroup(ncols_left, Int[]), (0, 0)
    end
    cidx = Dict(c => i for (i, c) in enumerate(cols))
    M = zero_matrix(ZZ, length(liverows), length(cols))
    for (i, row) in enumerate(liverows), (c, v) in row; M[i, cidx[c]] = ZZ(v); end
    dmaxabs = maximum(abs(M[i,j]) for i in 1:size(M,1), j in 1:size(M,2))
    t1 = time(); S = snf(M); tsnf = time() - t1
    diag = [S[i, i] for i in 1:min(size(S)...)]
    nzd = [abs(d) for d in diag if !iszero(d)]
    snfmax = isempty(nzd) ? 0 : maximum(nzd)
    tors = [Int(d) for d in nzd if d > 1]
    # independent check: SNF of the ORIGINAL dense matrix is not available here (rows were mutated); check done separately
    push!(Main.STATS, (label=Main.LABEL[], ngens=ncols, nrels=length(rows), nnz0=nnz0, maxrow0=maxrow0, maxabs0=maxabs0, elim=neliminated,
        peakrow=peakrow, maxabs=maxabs, skipped=skipped, dr=size(M,1), dc=size(M,2), dmaxabs=Int(dmaxabs), snfmax=Int(snfmax), tel=tel, tsnf=tsnf, check=true))
    return AbGroup(ncols_left - length(nzd), tors), size(M)
end
end)
subgroup_of_S(k, gens...) = (S = symmetric_group(k); sub(S, [cperm(S, g...) for g in gens])[1])
groups = [("S3", () -> symmetric_group(3)), ("S4", () -> symmetric_group(4)), ("D5", () -> dihedral_group(PermGroup, 10)),
          ("D7", () -> dihedral_group(PermGroup, 14)), ("A5", () -> alternating_group(5)),
          ("C2xS3", () -> subgroup_of_S(6, [[1,2,3,4,5,6]], [[1,6],[2,5],[3,4]])), ("S5", () -> symmetric_group(5))]
which = get(ENV, "ROUTE", "both")
for (nm, mk) in groups
    G = mk(); st = bc_structure(G; name=nm)
    LABEL[] = "thm52 $nm n=2"; r = bc(st, 2); println(nm, " thm5.2 n=2: ", r.total)
    if which != "thm52" && nm != "S5" || (nm == "S5" && get(ENV,"DIRECT_S5","0")=="1")
        LABEL[] = "direct $nm n=2"; t = @elapsed (b, info) = bc_direct(G, 2); println(nm, " direct n=2: ", b, "  ", round(t,digits=1), "s")
        b == r.total || println("   !!! MISMATCH")
    end
end
LABEL[] = "thm52 S6 n=2"; G = symmetric_group(6); println("S6 thm5.2: ", bc(bc_structure(G; name="S6"), 2).total)
open(joinpath(ENV["OUT"]), "w") do io
    println(io, "label\tngens\tnrels\tnnz0\tmaxrow0\tmaxabs0\telim\tpeakrow\tmaxabs\tskipped\tdense_r\tdense_c\tdense_maxabs\tsnfmax\tt_elim\tt_snf")
    for s in STATS
        println(io, join((s.label, s.ngens, s.nrels, s.nnz0, s.maxrow0, s.maxabs0, s.elim, s.peakrow, s.maxabs, s.skipped, s.dr, s.dc, s.dmaxabs, s.snfmax, round(s.tel,digits=4), round(s.tsnf,digits=4)), '\t'))
    end
end
println("calls: ", length(STATS), "  total skipped overflow ops: ", sum(s.skipped for s in STATS))
