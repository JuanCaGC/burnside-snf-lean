# Load original definitions without dispatching the selected mode.
p="/Users/juancagc/Groups/bc/validate.jl"
s=first(split(read(p,String), "\nmode = isempty(ARGS)"))
include_string(Main,s,p)
st=bc_structure(cyclic_group(PermGroup,3);name="C3")
check("AUDIT injected wrong expectation",st,2,"Z^999")
summary()
@assert T.bad==1
println("AUDIT intentionally failed check did not throw; original script ends after summary()")
