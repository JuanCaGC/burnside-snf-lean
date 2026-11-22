# Audit-only; existing project sources are included read-only.
include("/Users/juancagc/Groups/bc/BurnsideC.jl")
using .BurnsideC, Oscar, Random
const B = BurnsideC
println("Julia=",VERSION," Oscar=",pkgversion(Oscar)," GAP=",GAP.evalstr("GAPInfo.Version"))
a=Int(1)<<32
rows=[B.Row(1=>1,2=>a),B.Row(1=>a)]
A,U,V,D=B.certify_snf(rows,2)
println("OVERFLOW input=",A," exact_D=",D," det=",det(A))
println("OVERFLOW cokernel_group=",B.cokernel_group(deepcopy(rows),2))
@assert D[1,1]==1 && abs(D[2,2])==ZZ(2)^64
@assert first(B.cokernel_group(deepcopy(rows),2)).free==1
println("OVERFLOW reproduced: original finite Z/(2^64), routine returns Z")
Random.seed!(20261110)
for t in 1:500
 m=rand(0:7); n=rand(0:7)
 rs=[B.Row(j=>v for j in 1:n for v in [rand(-4:4)] if v!=0) for i in 1:m]
 aa,uu,vv,dd=B.certify_snf(rs,n)
 ds=[abs(Int(dd[i,i])) for i in 1:min(m,n) if dd[i,i]!=0]
 expected=AbGroup(n-length(ds),filter(>(1),ds))
 @assert B.cokernel_group(deepcopy(rs),n)[1]==expected
end
println("RANDOM 500 exact-SNF comparisons passed")
for n in (0,-1)
 println("BC_INVALID_DEGREE n=",n," value=",bc(cyclic_group(PermGroup,3),n).total)
end
println("AB_ZERO_MODULUS value=",ab("Z/0")," (mathematically should be Z or rejected)")
println("AB_ZERO_MULT equalzero=",ab("(Z/2)^0")==ab("0")," value=",ab("(Z/2)^0"))
