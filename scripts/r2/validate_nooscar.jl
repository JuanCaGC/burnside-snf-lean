# R2: subset of bc/validate.jl `quick()` that needs only `bc` (no GAP calls inside Julia): expected values copied from validate.jl.
# usage: julia validate_nooscar.jl DUMPDIR [path/to/BurnsideC.jl]
include(joinpath(@__DIR__, "shim_nooscar.jl"))
dumpdir = ARGS[1]
B = load_burnside(length(ARGS) >= 2 ? ARGS[2] : "/home/user/burnside-snf-lean/vendor/groups/bc/BurnsideC.jl")
cases = [   # (dump name, n, expected string as in validate.jl)
 ("S3",2,"Z/2"),("S3",3,"0"),("S4",2,"(Z/2)^3"),("S4",3,"0"),
 ("S5",2,"(Z/2)^6 × Z/4"),("S5",3,"0"),
 ("S6",2,"(Z/2)^31 × (Z/4)^3 × Z/8"),("S6",3,"(Z/2)^5 × Z/4"),
 ("A5",2,"(Z/2)^3"),("A5",3,"0"),("A5",4,"0"),
 ("C2xS3",2,"(Z/2)^5 × Z/4"),("C2xS3",3,"0"),
 ("D4",2,"(Z/2)^3"),
 ("He3",2,"Z^26"),("He3",3,"Z^4"),
 ("He5",2,"Z^124"),("He5",3,"(Z/2)^36 × Z^36"),
 ("A6",2,"(Z/2)^7 × Z/4 × Z"),("A6",3,"Z/2 × Z"),("A6",4,"0"),
 ("S7",2,"(Z/2)^57 × (Z/4)^12 × (Z/8)^2 × Z/3"),("S7",3,"(Z/2)^16 × Z/4"),
 ("S8",2,"(Z/2)^290 × (Z/4)^30 × (Z/8)^6 × Z/16 × (Z/3)^2 × Z"),("S8",3,"(Z/2)^122 × (Z/4)^4 × Z/8 × Z"),
]
only = get(ENV, "ONLY", "")
ok = 0; bad = 0; tot = 0.0
structs = Dict{String,Any}()
for (nm, n, e) in cases
    (isempty(only) || nm in split(only, ",")) || continue
    st = get!(structs, nm) do; load_structure(B, joinpath(dumpdir, nm * ".txt"); name=nm); end
    r = B.bc(st, n)
    good = r.total == B.ab(e)
    global ok += good; global bad += !good; global tot += r.seconds
    println(rpad(good ? "[ OK ]" : "[FAIL]", 8), rpad("BC_$n($nm)", 14), rpad(string(r.total), 50), round(r.seconds; digits=2), " s")
end
println("passed: $ok  failed: $bad   total bc() time: $(round(tot; digits=2)) s")
