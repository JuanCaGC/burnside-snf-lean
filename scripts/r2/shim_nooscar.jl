# R2 harness (UNTRUSTED): load the student's BurnsideC.jl (or a patched copy) WITHOUT Oscar.
#
# Oscar/Nemo is not installable in this container (see docs/reports/R2_julia_review.md), so `using Oscar` is textually
# replaced by a tiny stub providing exactly what BurnsideC.jl uses from it on the code paths of `bc`/`bn_quotient`/`cokernel_group`:
#   ZZ, zero_matrix(ZZ,m,n), snf(M)  (own dense BigInt Smith form: diagonal only), a dummy `GAP.GapObj` type.
# GAP-dependent entry points (`bc_structure`, `bc_direct`) are NOT usable; the structure comes from `load_structure(file)`,
# a text dump written by dump_bcstructure.g from the *unmodified* bc_structure.g.
# The student's file is read, never written.
const STUB = raw"""
module GAP
struct GapObj end
end
const ZZ = BigInt
zero_matrix(::Type{BigInt}, m::Int, n::Int) = zeros(BigInt, m, n)
const MAXCOEF = Ref(0)                    # max |coefficient| seen by an instrumented elimination (measurement variant only)
const SNFSTATS = Ref(0.0)                  # seconds spent in the stub snf (NOT Nemo/FLINT: reported separately in R2)
snf(M::Matrix{BigInt}) = (t = time(); r = _snf(M); SNFSTATS[] += time() - t; r)
function _snf(M::Matrix{BigInt})            # dense Smith normal form (diagonal entries), pivot = least |entry|
    A = copy(M); m, n = size(A)
    D = zeros(BigInt, m, n)
    t = 1
    while t <= min(m, n)
        # find nonzero entry of least absolute value in A[t:m, t:n]
        best = nothing; bv = zero(BigInt)
        for i in t:m, j in t:n
            v = abs(A[i, j])
            if v != 0 && (best === nothing || v < bv); best = (i, j); bv = v; end
        end
        best === nothing && break
        i, j = best
        A[[t, i], :] = A[[i, t], :]; A[:, [t, j]] = A[:, [j, t]]
        done = false
        while !done
            done = true
            p = A[t, t]
            for i in t+1:m
                if A[i, t] != 0
                    q = div(A[i, t], p); A[i, :] -= q .* A[t, :]
                    if A[i, t] != 0; A[[t, i], :] = A[[i, t], :]; done = false; break; end
                end
            end
            done || continue
            p = A[t, t]
            for j in t+1:n
                if A[t, j] != 0
                    q = div(A[t, j], p); A[:, j] -= q .* A[:, t]
                    if A[t, j] != 0; A[:, [t, j]] = A[:, [j, t]]; done = false; break; end
                end
            end
            done || continue
            p = A[t, t]                      # divisibility: p must divide the remaining block
            for i in t+1:m, j in t+1:n
                if A[i, j] % p != 0
                    A[t, :] += A[i, :]; done = false; break
                end
            end
        end
        D[t, t] = abs(A[t, t]); t += 1
    end
    return D
end
"""

function load_burnside(path::AbstractString; modname::Symbol=:R2Loader)
    src = read(path, String)
    occursin("using Oscar", src) || error("expected `using Oscar` in $path")
    src = replace(src, "using Oscar" => STUB; count=1)
    m = Module(modname)
    Core.eval(m, :(using Base: @elapsed))
    Base.include_string(m, src, path)      # defines the module `BurnsideC` inside m
    return Base.invokelatest(getfield, m, :BurnsideC)
end

"""Parse the text dump of dump_bcstructure.g into a BCStruct of the loaded module B."""
function load_structure(B, file::AbstractString; name::AbstractString="G")
    lines = readlines(file)
    gap_ms = 0.0; order = 0; nmin = 1; nmax = typemax(Int)
    hcl = B.HClass[]
    cur = nothing
    flush() = nothing
    hd = nothing; pairs = Dict{Symbol,Any}[]; curpair = nothing
    function closeH!()
        hd === nothing && return
        push!(hcl, B.HClass("?", hd.d, String[], hd.cs, hd.cz, hd.ns, pairs))
    end
    for ln in lines
        f = split(ln)
        if f[1] == "GAP_MS"; gap_ms = parse(Float64, f[2]) / 1000
        elseif f[1] == "ORDER"; order = parse(Int, f[2])
        elseif f[1] == "NRANGE"; nmin, nmax = parse(Int, f[2]), parse(Int, f[3])
        elseif f[1] == "H"
            closeH!(); pairs = Dict{Symbol,Any}[]
            hd = (d=parse.(Int, split(f[2], ",")), cs=parse(Int, f[3]), cz=parse(Int, f[4]), ns=parse(Int, f[5]))
        elseif f[1] == "P"
            curpair = Dict{Symbol,Any}(:Ydesc => "Y", :Ysize => parse(Int, f[2]), :orbitsize => parse(Int, f[3]),
                                       :stabsize => parse(Int, f[4]), :mats => Any[])
            push!(pairs, curpair)
        elseif f[1] == "M"
            push!(curpair[:mats], [parse.(Int, split(r, ",")) for r in split(f[2], ";")])
        end
    end
    closeH!()
    return hasfield(B.BCStruct, :nmin) ? B.BCStruct(String(name), order, hcl, gap_ms, nmin, nmax) : B.BCStruct(String(name), order, hcl, gap_ms)
end
