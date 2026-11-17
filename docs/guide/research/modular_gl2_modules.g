LoadPackage("ctbllib");
dims:=function(M) return List(MTX.CompositionFactors(M),x->x.dimension); end;
# ---- GL(2,2)
G:=GL(2,2); V:=GModuleByMats(GeneratorsOfGroup(G),GF(2));
Print("GL22: V irreducible: ",MTX.IsIrreducible(V),"  V dual ~ V: ",MTX.IsomorphismModules(V,DualGModule(V))<>fail,"\n");
pts:=Orbit(G,[1,0]*Z(2)^0,OnLines);
P:=PermutationGModule(Action(G,pts,OnLines),GF(2));
Print("GL22 perm on P^1 (",Length(pts)," pts): indecomposable summand dims ",List(MTX.Indecomposition(P),x->x[2].dimension),"\n");
# ---- GL(2,3)
G:=GL(2,3); V:=GModuleByMats(GeneratorsOfGroup(G),GF(3));
Print("GL23: V irreducible: ",MTX.IsIrreducible(V),"\n");
VV:=TensorProductGModule(V,V);
Print("V(x)V comp factor dims: ",dims(VV),"\n");
S2:=V; 
pts:=Orbit(G,[1,0]*Z(3)^0,OnLines);
P:=PermutationGModule(Action(G,pts,OnLines),GF(3));
Print("perm on P^1 (",Length(pts)," pts): summand dims ",List(MTX.Indecomposition(P),x->x[2].dimension),"\n");
H:=SylowSubgroup(G,2);
Q:=PermutationGModule(Action(G,RightCosets(G,H),OnRight),GF(3));
Print("perm on G/Syl2: dim ",Q.dimension," comp factors ",dims(Q)," #max submods ",Length(MTX.BasesMaximalSubmodules(Q))," #min submods ",Length(MTX.BasesMinimalSubmodules(Q))," indecomposable: ",MTX.IsIndecomposable(Q),"\n");
# unipotent on F_3^2 (Maschke failure)
U:=GModuleByMats([[[1,1],[0,1]]*Z(3)^0],GF(3));
Print("C3 on F3^2: irreducible ",MTX.IsIrreducible(U),", indecomposable ",MTX.IsIndecomposable(U),"\n");
# Brauer characters of 2-dim simples
t:=CharacterTable(GL(2,3)); b:=t mod 3;
Print("orders: ",OrdersClassRepresentatives(b)," sizes ", SizesConjugacyClasses(b),"\n");
for c in Irr(b) do Print(c[1]," : ",List([1..Length(c)],i->c[i]),"\n"); od;
Print("p-regular classes of GL23: ",Length(Filtered(OrdersClassRepresentatives(t),o->o mod 3<>0)),"\n");
