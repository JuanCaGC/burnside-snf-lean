include(joinpath(ENV["BC_DIR"], "BurnsideC.jl"))
using .BurnsideC, Oscar, Printf
const BC = BurnsideC
const CAP = Any[]
Core.eval(BC, :(cokernel_group(rows::Vector{Row}, ncols::Int) = (push!(Main.CAP, (deepcopy(rows), ncols)); (AbGroup(), (0,0)))))
subgroup_of_S(k, gens...) = (S = symmetric_group(k); sub(S, [cperm(S, g...) for g in gens])[1])
cases = [("S4", () -> symmetric_group(4), 2), ("A5", () -> alternating_group(5), 2),
         ("C2xS3", () -> subgroup_of_S(6, [[1,2,3,4,5,6]], [[1,6],[2,5],[3,4]]), 2), ("S5", () -> symmetric_group(5), 2),
         ("D7", () -> dihedral_group(PermGroup, 14), 2)]
for (nm, mk, n) in cases
    empty!(CAP); G = mk(); bc_direct(G, n)
    rows, nc = CAP[end]; nr = length(rows)
    A = zero_matrix(ZZ, nr, nc); for (i,row) in enumerate(rows), (j,v) in row; A[i,j] = ZZ(v); end
    D, U, V = Oscar.snf_with_transform(A)
    d = [abs(D[i,i]) for i in 1:min(nr,nc) if !iszero(D[i,i])]
    pred(p) = nc - length(d) + count(x -> mod(x, p) == 0, d)      # dim_Fp of coker mod p = ncols - rank_p(A)
    out = String[]
    for p in (2, 3, 5, 7)
        F = GF(p); Ap = matrix(F, [Int(A[i,j]) for i in 1:nr, j in 1:nc])
        meas = nc - rank(Ap)
        push!(out, "p=$p: ncols-rank_p=$meas predicted=$(pred(p)) $(meas == pred(p) ? "OK" : "MISMATCH")")
    end
    println(nm, " ", nr, "x", nc, "  ", join(out, " | "))
end
