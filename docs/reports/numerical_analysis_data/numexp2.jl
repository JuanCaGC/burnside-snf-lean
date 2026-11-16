include(joinpath(ENV["BC_DIR"], "BurnsideC.jl"))
using .BurnsideC, Oscar, Printf
const BC = BurnsideC
const CAP = Any[]
Core.eval(BC, :(cokernel_group(rows::Vector{Row}, ncols::Int) = (push!(Main.CAP, (deepcopy(rows), ncols)); (AbGroup(), (0,0)))))
subgroup_of_S(k, gens...) = (S = symmetric_group(k); sub(S, [cperm(S, g...) for g in gens])[1])
cases = [("S4", () -> symmetric_group(4)), ("A5", () -> alternating_group(5)),
         ("C2xS3", () -> subgroup_of_S(6, [[1,2,3,4,5,6]], [[1,6],[2,5],[3,4]])), ("S5", () -> symmetric_group(5))]
for (nm, mk) in cases
    empty!(CAP); G = mk(); t = @elapsed bc_direct(G, 2)
    rows, nc = CAP[end]
    nr = length(rows)
    A = zero_matrix(ZZ, nr, nc)
    for (i,row) in enumerate(rows), (j,v) in row; A[i,j] = ZZ(v); end
    nnz = sum(length, rows)
    t1 = @elapsed D1 = snf(A)
    d = [D1[i,i] for i in 1:min(nr,nc)]; nzd = [abs(x) for x in d if !iszero(x)]
    tors = sort([Int(x) for x in nzd if x > 1])
    t2 = @elapsed (D, U, V) = Oscar.snf_with_transform(A)
    mxU = maximum(abs(U[i,j]) for i in 1:nr, j in 1:nr); mxV = maximum(abs(V[i,j]) for i in 1:nc, j in 1:nc)
    nzU = count(!iszero, [U[i,j] for i in 1:nr, j in 1:nr]) / nr^2
    @printf("%-6s %4dx%-4d nnz=%5d (%.2f%%) | GAP+build %.1fs | dense snf %.2fs rank %d tors %s | snf_with_transform %.2fs  max|U|=%s max|V|=%s  U density %.1f%%\n",
            nm, nr, nc, nnz, 100*nnz/(nr*nc), t, t1, length(nzd), tors, t2, mxU, mxV, 100*nzU)
end
