# REVIEW: Untrusted GROUP 1 transport. GAP permutations act on the right:
# the row i, column j product applies i first, then j.
using Oscar

function make_group(spec)
    m = match(r"^([SACD])(\d+)$", spec)
    if m !== nothing
        k = parse(Int, m[2]); k >= 1 || error("group parameter must be positive")
        m[1] == "S" && return symmetric_group(k)
        m[1] == "A" && return alternating_group(k)
        m[1] == "C" && return cyclic_group(PermGroup, k)
        return dihedral_group(PermGroup, 2k)
    elseif spec == "C2xS3"
        S = symmetric_group(6)
        return sub(S, [cperm(S, [1,2,3,4,5,6]), cperm(S, [1,6], [2,5], [3,4])])[1]
    elseif startswith(spec, "gens:")
        rows = [parse.(Int, split(r, ',')) for r in split(spec[6:end], ';')]
        d = length(first(rows)); S = symmetric_group(d)
        all(sort(r) == collect(1:d) for r in rows) || error("invalid generator image lists")
        return sub(S, [perm(S,r) for r in rows])[1]
    end
    error("expected S<k>, A<k>, D<p> (order 2p), C<k>, C2xS3 or gens:2,1,3;2,3,1")
end

function write_group(path, G; label="G")
    d = degree(G)
    es = sort(collect(G); by=g -> [i^g for i in 1:d])
    @assert isone(first(es))
    idx = Dict(g => i-1 for (i,g) in enumerate(es))
    open(path, "w") do io
        println(io, "GROUP 1\norder ", length(es), "\ntable")
        for a in es
            println(io, join([idx[a*b] for b in es], ' '))
        end
        println(io, "permutations ", d)
        for g in es
            println(io, join([i^g for i in 1:d], ' '))
        end
        println(io, "generators ", length(gens(G)))
        println(io, join([idx[g] for g in gens(G)], ' '))
        println(io, "label ", label)
    end
end

function read_group(path)
    lines = readlines(path); p = 1
    take() = (p <= length(lines) || error("truncated GROUP file"); s=lines[p]; p+=1; s)
    take() == "GROUP 1" || error("expected GROUP 1")
    m = match(r"^order ([1-9][0-9]*)$", take()); m === nothing && error("invalid order")
    k = parse(Int,m[1]); take() == "table" || error("expected table")
    rows = [parse.(Int,split(take())) for _ in 1:k]
    all(length(r)==k && all(0 .<= r .< k) for r in rows) || error("invalid table rows")
    T = reduce(vcat, permutedims.(rows))
    T[1,:] == T[:,1] == collect(0:k-1) || error("identity must be 0")
    all(sort(r)==collect(0:k-1) for r in rows) || error("table rows not permutations")
    all(T[T[a,b]+1,c] == T[a,T[b,c]+1] for a in 1:k, b in 1:k, c in 1:k) || error("table not associative")
    # A Cayley table suffices: right regular action x -> x*g.
    images = [[T[x,g]+1 for x in 1:k] for g in 1:k]
    generator_ids = nothing; label = "G"; had_perms = false
    while p <= length(lines)
        line = take()
        if startswith(line,"permutations ")
            had_perms && error("duplicate permutations")
            d = parse(Int, split(line)[2]); d > 0 || error("invalid degree")
            images = [parse.(Int,split(take())) for _ in 1:k]
            all(sort(r)==collect(1:d) for r in images) || error("invalid permutations")
            length(unique(images)) == k || error("representation must be faithful")
            all(images[T[a,b]+1] == images[b][images[a]] for a in 1:k, b in 1:k) || error("permutations disagree with table")
            had_perms = true
        elseif startswith(line,"generators ")
            generator_ids === nothing || error("duplicate generators")
            q = parse(Int,split(line)[2]); generator_ids = parse.(Int,split(take()))
            length(generator_ids)==q && all(0 .<= generator_ids .< k) || error("invalid generators")
        elseif startswith(line,"label ")
            label = line[7:end]; occursin(r"^[A-Za-z][A-Za-z0-9_]*$",label) || error("invalid label")
        else
            error("unexpected GROUP line: $line")
        end
    end
    S = symmetric_group(length(first(images)))
    ids = generator_ids === nothing ? collect(0:k-1) : generator_ids
    G = sub(S, [perm(S, images[i+1]) for i in ids])[1]
    Int(order(G)) == k || error("generators do not generate the table")
    return G, label
end
