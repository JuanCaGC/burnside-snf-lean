# Read-only educational execution; no existing source/data files are modified.
include("/Users/juancagc/Groups/bc/BurnsideC.jl")
using .BurnsideC, Oscar
const B = BurnsideC
st = bc_structure(symmetric_group(3); name="S3")
println("PAIR_CLASSES=",npairs(st))
rows = B.Row[]; width = 0
for h in st.hclasses, p in h.pairs
    ctx=B.CharCtx(h.d)
    perms=[B.char_perm(ctx,B._intmat(M)) for M in p[:mats]]
    cl=B.perm_closure(perms)
    block,nc=B.bn_quotient(h.d,2,cl === nothing ? perms : cl;return_presentation=true)
    println("BLOCK H=",h.Hdesc," Y=",p[:Ydesc]," invariants=",h.d,
            " H_conjugates=",h.classsize," action=",cl," shape=",(length(block),nc))
    println("CHARACTERS=",ctx.chars)
    println("GENERATORS=",[ms for ms in B.multisets(ctx.m,2) if B.generates_all(ctx,ms)])
    append!(rows,[B.Row(j+width=>v for (j,v) in row) for row in block])
    global width += nc
end
A=[[get(row,j,0) for j in 1:width] for row in rows]
println("A=",A)
source=readlines(joinpath(@__DIR__,"../../../certs/snf_certificates.txt"))
expected=[parse.(Int,split(s)) for s in source[3:12]]
@assert A==expected
println("EXACT_MATRIX_MATCH=PASS")
r=bc(st,2)
for s in r.summands
    println("SUMMAND H=",s.Hdesc," Y=",s.Ydesc," value=",s.value)
end
println("TOTAL=",r.total)
@assert r.total==ab("Z/2")
