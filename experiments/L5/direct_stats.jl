# Compare the exact local implementation with docs/spec/bc_definition.md.
const BC = get(ENV,"SNFCERT_BC_DIR",joinpath(homedir(),"Groups","bc"))
include(joinpath(BC,"BurnsideC.jl"))
using .BurnsideC, Oscar
include(joinpath(@__DIR__,"../../scripts/julia/group_io.jl"))
for (name,n) in [("C3",2),("C3",3),("C4",2),("S3",2),("S3",3),("D5",2),("S4",2),("C2xS3",2)]
    t=@elapsed result,info=bc_direct(make_group(name),n)
    println(name," n=",n," symbols=",info.ngens," relations=",info.nrels," group=",result," seconds=",round(t;digits=3))
end
