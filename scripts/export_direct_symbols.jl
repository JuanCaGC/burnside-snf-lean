# Export the generators (symbols (H,Y,beta)) of the DIRECT definition of BC_n(G), as enumerated by
# `bc_direct` in ~/Groups/bc, in a canonical form that does not depend on GAP's element order:
#   * group elements are permutations, written as image lists (1-based),
#   * H and Y are sorted lists of such permutations,
#   * a character is its value table on the elements of H (in that order), exponent of zeta_D
#     for D = exponent of G; beta is the sorted multiset of its characters.
# READ-ONLY use of ~/Groups/bc (copies the first part of `bc_direct`).
#   julia --project=/Users/juancagc/Groups/bc scripts/export_direct_symbols.jl GROUP N OUT
include("/Users/juancagc/Groups/bc/BurnsideC.jl")
using .BurnsideC, Oscar
const B = BurnsideC

function make_group(name)
    if (m = match(r"^S(\d+)$", name)) !== nothing
        return symmetric_group(parse(Int, m[1]))
    elseif (m = match(r"^D(\d+)$", name)) !== nothing
        return dihedral_group(PermGroup, 2 * parse(Int, m[1]))
    elseif (m = match(r"^C(\d+)$", name)) !== nothing
        return cyclic_group(PermGroup, parse(Int, m[1]))
    elseif name == "C2xS3"
        S = symmetric_group(6)
        return sub(S, [cperm(S, [1,2,3,4,5,6]), cperm(S, [1,6], [2,5], [3,4])])[1]
    end
    error("unknown group $name")
end

gname, n, out = ARGS[1], parse(Int, ARGS[2]), ARGS[3]
G = make_group(gname)
B.load_gap!()
raw = GAP.gap_to_julia(GAP.Globals.BCDirectData(B.gapobj(G)); recursive=true)
subs = [B.DSub(Int.(s[:elts]), Int.(s[:gens]), Int.(s[:d]),
               [Int.(e) for e in s[:exps]], BitSet(Int.(s[:cent])), BitSet(Int.(s[:elts])))
        for s in raw[:subs]]
allsubs = [Int.(s) for s in raw[:allsubs]]
allbits = [BitSet(s) for s in allsubs]

els = GAP.Globals.AsSSortedList(B.gapobj(G))
deg = Int(GAP.Globals.LargestMovedPoint(B.gapobj(G)))
deg = max(deg, 1)
perm_of(k) = Int.(GAP.gap_to_julia(GAP.Globals.ListPerm(els[k], deg)))
perms = [perm_of(k) for k in 1:Int(raw[:n])]
Dg = lcm([Int(GAP.Globals.Order(els[k])) for k in 1:Int(raw[:n])])

lines = String[]
eltpos(s, p) = searchsortedfirst(s.elts, p)
function charval(s, ctx, c, p)
    e = s.exps[eltpos(s, p)]
    return mod(sum(c[i] * e[i] * (ctx.D ÷ s.d[i]) for i in eachindex(e)), ctx.D)
end
ptxt(p) = join(p, " ")
sym_lines = String[]
for (i, s) in enumerate(subs)
    ctx = B.CharCtx(s.d)
    # order H's elements by permutation image list (canonical)
    order = sortperm([perms[p] for p in s.elts])
    helts = s.elts[order]
    ys = [y for y in eachindex(allsubs) if s.eltset ⊆ allbits[y] && allbits[y] ⊆ s.cent]
    for r in 1:n, β in B.multisets(ctx.m - 1, r)
        β = β .+ 1
        B.generates_all(ctx, β) || continue
        tables = sort([[charval(s, ctx, ctx.chars[bx], p) * (Dg ÷ ctx.D) for p in helts] for bx in β])
        for y in ys
            yelts = sort([perms[p] for p in allsubs[y]])
            push!(sym_lines, string("H=", join([ptxt(perms[p]) for p in helts], ","),
                                    " | Y=", join([ptxt(q) for q in yelts], ","),
                                    " | B=", join([join(t, " ") for t in tables], ",")))
        end
    end
end
open(out, "w") do io
    println(io, "# direct-definition symbols of BC_", n, "(", gname, ") from ~/Groups/bc bc_direct enumeration")
    println(io, "# degree=", deg, " |G|=", raw[:n], " exponent D=", Dg, " symbols=", length(sym_lines))
    println(io, "# line: H=<perm,...> | Y=<perm,...> | B=<table,...>  (perms: image lists; table: values mod D on H in listed order)")
    for l in sort(sym_lines); println(io, l); end
end
println(gname, " n=", n, ": ", length(sym_lines), " symbols, D=", Dg, " -> ", out)
