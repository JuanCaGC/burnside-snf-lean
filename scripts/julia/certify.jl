# Copied presentation/checks/printing logic from scripts/gen_cert.jl; untrusted.
const BC = get(ENV, "SNFCERT_BC_DIR", joinpath(homedir(), "Groups", "bc"))
include(joinpath(BC, "BurnsideC.jl"))
using .BurnsideC, Oscar
include(joinpath(@__DIR__, "group_io.jl"))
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



length(ARGS) in (3,4) || error("usage: certify.jl GROUPFILE N OUT [--direct]")
length(ARGS)==3 || ARGS[4]=="--direct" || error("unknown option")
G, gname = read_group(ARGS[1])
n = parse(Int,ARGS[2]); n >= 1 || error("N must be positive")
out = ARGS[3]
direct = length(ARGS)==4
if direct
    include(joinpath(@__DIR__, "direct_presentation.jl"))
    rows, ncols = B.spike_direct_presentation(G,n)
    pipeline, info = bc_direct(G,n)
    @assert (length(rows), ncols) == (info.nrels, info.ngens)
else
    st = bc_structure(G; name=gname)
    rows, ncols = presentation(st,n)
    pipeline = bc(st,n).total
end
original = deepcopy(rows)
A,U,V,D = certify_snf(rows,ncols)
product,du,dv,smith,nz = checks(A,U,V,D)
group = AbGroup(ncols-length(nz), [Int(x) for x in nz if x>1])
@assert product && abs(du)==abs(dv)==1 && smith && group==pipeline && rows==original
Ui,Vi = inv(U),inv(V)
@assert U*Ui == one(parent(U)) && V*Vi == one(parent(V))
mode = direct ? "bc_direct definition" : "bc Theorem 5.2"
open(out,"w") do io
    println(io,"CERT 1")
    println(io,gname," n=",n,"; ",mode)
    for (name,M) in zip(("A","U","V","D","Uinv","Vinv"),(A,U,V,D,Ui,Vi))
        print_matrix(io,name,M)
    end
end
println(gname," n=",n,"; ",mode,"; A=",size(A),"; group=",group)
println("U*A*V=D: ",product,"; integer inverses: true; Smith chain: ",smith)
println("wrote ",out)
