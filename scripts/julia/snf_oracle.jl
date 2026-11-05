# UNTRUSTED Smith-normal-form producer for `#bc_auto` (task F4).  Needs Julia + Oscar only (NOT BurnsideC.jl).
#
#   julia [--project=...] scripts/julia/snf_oracle.jl IN OUT
#
# IN : a text file with a title line and (at least) a block `A (m x n)` followed by m rows of n integers; this is
#      the relation matrix of the Lean model, written by `#bc_auto` (any `CERT 1` / legacy certificate also works:
#      only its first `A` block is read).
# OUT: a `CERT 1` file (docs/spec/formats.md) with A, U, V, D, Uinv, Vinv, where  U*A*V = D  (D = Smith normal form
#      from Oscar's `snf_with_transform`), U*Uinv = 1, V*Vinv = 1.
#
# Nothing here is trusted: Lean re-checks every identity with the kernel and compares A with its own matrix.
# macOS note: run Julia without Lake's DYLD_LIBRARY_PATH (Lean's LLVM clashes with Julia's); `#bc_auto` does this.
using Oscar

function read_A(path)
    lines = readlines(path)
    isempty(lines) && error("empty input file")
    title = lines[1]
    for (i, ln) in enumerate(lines)
        mt = match(r"^A \((\d+) x (\d+)\)$", ln)
        mt === nothing && continue
        r, c = parse(Int, mt[1]), parse(Int, mt[2])
        i + r <= length(lines) || error("truncated A block")
        A = zeros(BigInt, r, c)
        for k in 1:r
            vals = split(lines[i + k])
            length(vals) == c || error("row $(k-1) of A has $(length(vals)) entries, header says $c")
            for j in 1:c
                A[k, j] = parse(BigInt, vals[j])
            end
        end
        return title, A
    end
    error("no `A (m x n)` block in $path")
end

function to_zz(A::Matrix{BigInt})
    M = zero_matrix(ZZ, size(A, 1), size(A, 2))
    for i in axes(A, 1), j in axes(A, 2)
        M[i, j] = ZZ(A[i, j])
    end
    return M
end

big(M) = BigInt[BigInt(M[i, j]) for i in 1:nrows(M), j in 1:ncols(M)]

function print_matrix(io, name, M)
    println(io, name, " (", size(M, 1), " x ", size(M, 2), ")")
    for i in 1:size(M, 1)
        println(io, join([string(M[i, j]) for j in 1:size(M, 2)], " "))
    end
end

function main(args)
    length(args) == 2 || error("usage: snf_oracle.jl IN OUT")
    title, Ab = read_A(args[1])
    m, n = size(Ab)
    (m >= 1 && n >= 1) || error("A must have at least one row and one column")
    A = to_zz(Ab)
    D, U, V = snf_with_transform(A)
    Ui, Vi = inv(U), inv(V)
    # cheap sanity checks (BigInt arithmetic); Lean re-checks everything
    a, u, v, d = Ab, big(U), big(V), big(D)
    u * a * v == d || error("internal error: U*A*V != D")
    u * big(Ui) == one(u) || error("internal error: U*Uinv != 1")
    v * big(Vi) == one(v) || error("internal error: V*Vinv != 1")
    prefix = first(split(title, ";"))
    open(args[2], "w") do io
        println(io, "CERT 1")
        println(io, prefix, "; Oscar snf_with_transform of the Lean model's relation matrix")
        for (name, M) in zip(("A", "U", "V", "D", "Uinv", "Vinv"), (Ab, u, v, d, big(Ui), big(Vi)))
            print_matrix(io, name, M)
        end
    end
    println("snf_oracle: wrote ", args[2], " (A is ", m, " x ", n, ")")
end

main(ARGS)
