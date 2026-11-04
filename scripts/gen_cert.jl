# Generate an SNF certificate for BC_n(G) with the Julia/OSCAR implementation in ~/Groups/bc.
# READ-ONLY use of that repo: it is only `include`d; all output goes to the Lean project.
#
#   julia --project=/Users/juancagc/Groups/bc scripts/gen_cert.jl GROUP N OUT [EXPECTED]
#   GROUP in: S<k> (symmetric), A5, D<p> (dihedral of order 2p), C<k> (cyclic), C2xS3
#   EXPECTED (optional): value printed in the paper, e.g. "(Z/2)^5 × Z/4"; asserted if given.
#
# Generalises scripts/gen_c2s3_cert.jl (kept as the record of the first run).
#
# Output format = bc/snf_certificates.txt (title line, then "A (m x n)", "U ...", "V ...", "D ...",
# one matrix row per line).  The `presentation` and `checks` helpers below are copied from
# bc/verify_certificates.jl (which cannot be `include`d: it runs its whole battery on load).
const BC = "/Users/juancagc/Groups/bc"
include(joinpath(BC, "BurnsideC.jl"))
using .BurnsideC, Oscar
const B = BurnsideC

function presentation(st, n)
    rows = B.Row[]
    ncols = 0
    for h in st.hclasses, p in h.pairs
        ctx = B.CharCtx(h.d)
        perms = [B.char_perm(ctx, B._intmat(M)) for M in p[:mats]]
        cl = B.perm_closure(perms)
        block, width = B.bn_quotient(h.d, n, cl === nothing ? perms : cl;
                                     return_presentation=true)
        append!(rows, [B.Row(j + ncols => v for (j, v) in row) for row in block])
        ncols += width
    end
    return rows, ncols
end

function integer_det(M)
    a = BigInt[M[i,j] for i in 1:size(M,1), j in 1:size(M,2)]
    n = size(a, 1)
    n == 0 && return big(1)
    sign, previous = big(1), big(1)
    for k in 1:n-1
        pivot = findfirst(i -> a[i,k] != 0, k:n)
        pivot === nothing && return big(0)
        p = k + pivot - 1
        if p != k
            a[k,:], a[p,:] = copy(a[p,:]), copy(a[k,:])
            sign = -sign
        end
        for i in k+1:n, j in k+1:n
            value = a[k,k]*a[i,j] - a[i,k]*a[k,j]
            @assert rem(value, previous) == 0
            a[i,j] = div(value, previous)
        end
        previous = a[k,k]
        a[k+1:n,k] .= 0
    end
    return sign*a[n,n]
end

function checks(A, U, V, D)
    arrays = map(M -> BigInt[M[i,j] for i in 1:size(M,1), j in 1:size(M,2)], (A,U,V,D))
    a, u, v, d = arrays
    product = u*a*v == d
    du, dv = integer_det(U), integer_det(V)
    diagonal = all(i == j || iszero(D[i,j]) for i in 1:size(D,1), j in 1:size(D,2))
    diag = [abs(D[i,i]) for i in 1:min(size(D)...)]
    nz = filter(!iszero, diag)
    smith = diagonal && all(!iszero(diag[i]) for i in 1:length(nz)) &&
            all(iszero(rem(nz[i+1], nz[i])) for i in 1:length(nz)-1)
    return product, du, dv, smith, nz
end

function print_matrix(io, name, M)
    println(io, name, " (", size(M,1), " x ", size(M,2), ")")
    for i in 1:size(M,1)
        println(io, join([string(M[i,j]) for j in 1:size(M,2)], " "))
    end
end


function make_group(name)
    if (m = match(r"^S(\d+)$", name)) !== nothing
        return symmetric_group(parse(Int, m[1]))
    elseif name == "A5"
        return alternating_group(5)
    elseif (m = match(r"^D(\d+)$", name)) !== nothing
        return dihedral_group(PermGroup, 2 * parse(Int, m[1]))
    elseif (m = match(r"^C(\d+)$", name)) !== nothing
        return cyclic_group(PermGroup, parse(Int, m[1]))
    elseif name == "C2xS3"
        # as in bc/validate.jl `group_C2S3`: second generator is the single permutation (1 6)(2 5)(3 4)
        S = symmetric_group(6)
        return sub(S, [cperm(S, [1,2,3,4,5,6]), cperm(S, [1,6], [2,5], [3,4])])[1]
    end
    error("unknown group $name")
end

gname, n, out = ARGS[1], parse(Int, ARGS[2]), ARGS[3]
expected = length(ARGS) >= 4 ? ab(ARGS[4]) : nothing
t0 = time()
st = bc_structure(make_group(gname); name=gname)
rows, ncols = presentation(st, n)
original = deepcopy(rows)
t1 = time()
A, U, V, D = certify_snf(rows, ncols)
t2 = time()
product, du, dv, smith, nz = checks(A, U, V, D)
group = AbGroup(ncols - length(nz), [Int(x) for x in nz if x > 1])
pipeline = bc(st, n).total
println(gname, " n=", n, ": ", npairs(st), " [H,Y] blocks; A size = ", size(A),
        "; structure+presentation ", round(t1 - t0; digits=1), " s; certify_snf ", round(t2 - t1; digits=1), " s")
println("U*A*V == D: ", product, "; det(U) = ", du, "; det(V) = ", dv, "; Smith chain: ", smith)
println("certificate group = ", group, "; bc(st, n).total = ", pipeline, "; match: ", pipeline == group)
expected === nothing || println("paper value = ", expected, "; match: ", group == expected)
@assert product && abs(du) == abs(dv) == 1 && smith
@assert group == pipeline && rows == original
expected === nothing || @assert group == expected
open(out, "w") do io
    println(io, gname, " n=", n, "; all ", npairs(st), " [H,Y] blocks")
    # exact integer inverses (untrusted helper: Lean re-checks U*Uinv = 1, V*Vinv = 1)
    Ui, Vi = inv(U), inv(V)
    @assert U * Ui == one(parent(U)) && V * Vi == one(parent(V))
    for (name, M) in zip(("A", "U", "V", "D", "Uinv", "Vinv"), (A, U, V, D, Ui, Vi))
        print_matrix(io, name, M)
    end
end
println("wrote ", out)
