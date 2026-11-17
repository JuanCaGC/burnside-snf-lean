Print("ctbllib: ", LoadPackage("ctbllib"), "\n");
for spec in [[GL(2,2),2],[GL(2,3),3]] do
  G:=spec[1]; p:=spec[2];
  t:=CharacterTable(G); b:=t mod p;
  Print("|G|=",Size(G)," p=",p," brauer=", b<>fail, "\n");
  if b<>fail then
    Print("Irr degrees: ", List(Irr(t),x->x[1]), "\n");
    ib:=Irr(b);
    Print("IBr degrees: ", List(ib,x->x[1]), "\n");
    D:=DecompositionMatrix(b);
    Print("Decomposition matrix:\n"); Display(D);
    C:=TransposedMat(D)*D;
    Print("Cartan:\n"); Display(C);
    Print("PIM dims: ", List(C, r->Sum([1..Length(r)],i->r[i]*ib[i][1])), "\n");
    Print("blocks: ", PrimeBlocks(t,p).block, "\n");
    Print("classes of t: ", List(ConjugacyClasses(t),c->OrdersClassRepresentatives(t)), "\n");
  fi;
od;
