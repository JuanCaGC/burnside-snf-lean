include(joinpath(@__DIR__, "../../scripts/julia/group_io.jl"))
using Test
@testset "GROUP 1" begin
    for (spec,k) in [("S3",6),("S4",24),("C2xS3",12),("A4",12),("D5",10),("C3",3),
                     ("gens:2,1,3;2,3,1",6)]
        G = make_group(spec)
        name = startswith(spec,"gens:") ? "Generated" : spec
        file = joinpath(@__DIR__,name*".group")
        write_group(file,G; label=name)
        H,label = read_group(file)
        @test Int(order(H))==k
        @test label==name
        @test collect(gens(H))==collect(gens(G))
        println("GROUP roundtrip ",name," order=",order(H)," generators preserved")
    end
    src=readlines(joinpath(@__DIR__,"S3.group"))
    table=src[1:9] # header, order, table, six rows
    bare=joinpath(@__DIR__,"S3-table.group")
    write(bare,join(table,'\n')*"\nlabel S3table\n")
    G,_=read_group(bare)
    @test Int(order(G))==6
    println("table-only S3 order=",order(G)," degree=",degree(G))
    bad=copy(src); bad[4]="1 0 2 3 4 5"
    file=joinpath(@__DIR__,"bad-identity.group")
    write(file,join(bad,'\n')*"\n")
    @test_throws ErrorException read_group(file)
    # Change a permutation label while keeping the Cayley table.
    bad=copy(src); bad[11],bad[12]=bad[12],bad[11]
    file=joinpath(@__DIR__,"bad-permutations.group")
    write(file,join(bad,'\n')*"\n")
    @test_throws ErrorException read_group(file)
end
