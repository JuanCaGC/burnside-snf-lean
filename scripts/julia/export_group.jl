# Standalone group exporter: no repository data input, only CLI arguments.
include(joinpath(@__DIR__, "group_io.jl"))
if ARGS == ["--version"]
    println("snfcert-export-group-v1 Julia=", VERSION, " Oscar=", pkgversion(Oscar))
else
    length(ARGS) == 2 || error("usage: export_group.jl SPEC OUT")
    G = make_group(ARGS[1])
    label = startswith(ARGS[1], "gens:") ? "Generated" : ARGS[1]
    write_group(ARGS[2], G; label)
    println("GROUP 1 ", label, " order=", order(G), " degree=", degree(G), " wrote ", ARGS[2])
end
