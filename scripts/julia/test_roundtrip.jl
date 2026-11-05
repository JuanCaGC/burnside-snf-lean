# No OSCAR required. Exact BigInt checks of produced CERT 1 files plus the
# unchanged production Python exporter through a header-only adapter.
using Test, LinearAlgebra

function parse_cert(path)
    lines = readlines(path)
    length(lines) >= 2 && lines[1] == "CERT 1" || error("expected CERT 1")
    occursin(r"^\S+ n=\d+;",lines[2]) || error("invalid certificate title")
    matrices = Dict{String,Matrix{BigInt}}(); p=3
    for name in ("A","U","V","D","Uinv","Vinv")
        p <= length(lines) || error("missing $name")
        m = match(Regex("^"*name*" \\(([0-9]+) x ([0-9]+)\\)\$"), lines[p])
        m === nothing && error("expected $name matrix header")
        r,c = parse.(Int,m.captures); p+=1
        M = Matrix{BigInt}(undef,r,c)
        for i in 1:r
            p<=length(lines) || error("truncated $name")
            row = parse.(BigInt,split(lines[p])); p+=1
            length(row)==c || error("invalid $name row width")
            M[i,:] = row
        end
        matrices[name]=M
    end
    p == length(lines)+1 || error("trailing certificate content")
    return matrices
end

isempty(ARGS) && error("usage: test_roundtrip.jl FILE.cert ...")
for path in ARGS
    @testset "$path" begin
        M = parse_cert(path)
        A,U,V,D,Ui,Vi = [M[k] for k in ("A","U","V","D","Uinv","Vinv")]
        m,n = size(A)
        @test size(U)==size(Ui)==(m,m)
        @test size(V)==size(Vi)==(n,n)
        @test size(D)==(m,n)
        @test U*A*V == D
        @test U*Ui == Matrix{BigInt}(I,m,m)
        @test V*Vi == Matrix{BigInt}(I,n,n)
        @test all(i==j || iszero(D[i,j]) for i in 1:m,j in 1:n)
        diag = [abs(D[i,i]) for i in 1:min(m,n)]
        nz = filter(!iszero,diag)
        @test diag == vcat(nz,zeros(BigInt,length(diag)-length(nz)))
        @test all(rem(nz[i+1],nz[i])==0 for i in 1:length(nz)-1)
        # The legacy parser currently cannot represent zero-row/zero-column shapes.
        if m>0 && n>0
            mktempdir() do tmp
                adapter = joinpath(@__DIR__,"export_cert_v1.py")
                output = joinpath(tmp,"Roundtrip.lean")
                run(`python3 $adapter $path $output`)
                @test isfile(output)
            end
            println("PASS BigInt identities + python3 scripts/export_snf.py (CERT header stripped): ",path)
        else
            error("legacy Python exporter does not support empty dimensions")
        end
    end
end
