# R2 (usage BCStructureTimed(G, nmin, nmax): nmin=1,nmax=99 reproduces the student's algorithm): line-by-line copy of BCStructure from bc/bc_structure.g (commit 055d1b5) with timers around each GAP call, to attribute time.
# The algorithm is NOT changed; only Runtime() bookkeeping is added.  Per-H records go to TIMES.
TIMES := [];
BCStructureTimed := function(G, nmin, nmax)
  local res, cl, H, gens, d, C, N, Ys, inter, orbs, orb, Y, S, mats, g, M, pairs, desc, t0, t, R, tcl, minrank, p, rk;
  res := [];
  t0 := Runtime();
  cl := ConjugacyClassesSubgroups(G);
  tcl := Runtime() - t0;
  Print("ConjugacyClassesSubgroups: ", tcl, " ms, ", Length(cl), " classes\n");
  for cl in cl do
    H := Representative(cl);
    if Size(H) > 1 and IsAbelian(H) then
      R := rec_init();
      t := Runtime();
      gens := IndependentGeneratorsOfAbelianGroup(H);
      d    := List(gens, Order);
      # max p-rank = min number of generators of H^
      rk := Maximum(List(Set(Concatenation(List(d, PrimeDivisors))), p -> Number(d, q -> q mod p = 0)));
      if rk > nmax or (d = [2] and nmin >= 2) then Add(TIMES, rec_skipped(d, rk)); continue; fi;
      C    := Centralizer(G, H);
      N    := Normalizer(G, H);
      R.t_CN := Runtime() - t; t := Runtime();
      if Size(C) = Size(H) then
        Ys := [H];
      else
        inter := IntermediateSubgroups(C, H);
        Ys := Concatenation([H], inter.subgroups, [C]);
      fi;
      R.t_inter := Runtime() - t; R.nYs := Length(Ys); t := Runtime();
      orbs  := Orbits(N, Ys, OnPoints);
      R.t_orbits := Runtime() - t; R.norbs := Length(orbs); t := Runtime();
      pairs := [];
      for orb in orbs do
        Y := orb[1];
        S := Normalizer(N, Y);
        mats := [];
        for g in SmallGeneratingSet(S) do
          M := List(gens, x -> IndependentGeneratorExponents(H, x^g));
          if M <> IdentityMat(Length(d)) then Add(mats, M); fi;
        od;
        if Size(Y) <= 2000 then desc := StructureDescription(Y);
        else desc := Concatenation("order ", String(Size(Y))); fi;
        Add(pairs, rec(Ysize := Size(Y), orbitsize := Length(orb), stabsize := Size(S), mats := mats));
      od;
      R.t_stab := Runtime() - t;
      R.d := d; R.rk := rk; R.Csize := Size(C); R.Hsize := Size(H);
      Add(TIMES, R);
      Add(res, rec(d := d, pairs := pairs));
    fi;
  od;
  return res;
end;
rec_init := function() return rec(t_CN := 0, t_inter := 0, t_orbits := 0, t_stab := 0, nYs := 0, norbs := 0, d := [], rk := 0, Csize := 0, Hsize := 0, skipped := false); end;
rec_skipped := function(d, rk) local r; r := rec_init(); r.d := d; r.rk := rk; r.skipped := true; return r; end;
ReportTimes := function()
  local tot, k, r, srt;
  tot := rec(CN := 0, inter := 0, orbits := 0, stab := 0);
  for r in TIMES do if not r.skipped then
    tot.CN := tot.CN + r.t_CN; tot.inter := tot.inter + r.t_inter; tot.orbits := tot.orbits + r.t_orbits; tot.stab := tot.stab + r.t_stab;
  fi; od;
  Print("sum over H (ms): Centralizer+Normalizer ", tot.CN, "  IntermediateSubgroups ", tot.inter, "  Orbits(N,Ys) ", tot.orbits, "  Normalizer(N,Y)+SmallGeneratingSet+matrices ", tot.stab, "\n");
  Print("H kept: ", Number(TIMES, r -> not r.skipped), "  skipped by rank>nmax: ", Number(TIMES, r -> r.skipped), "\n");
  srt := ShallowCopy(Filtered(TIMES, r -> not r.skipped));
  Sort(srt, function(a,b) return a.t_CN+a.t_inter+a.t_orbits+a.t_stab > b.t_CN+b.t_inter+b.t_orbits+b.t_stab; end);
  for r in srt{[1..Minimum(5, Length(srt))]} do
    Print("  d=", r.d, " |C|=", r.Csize, " #Y=", r.nYs, " #orbits=", r.norbs, "  CN=", r.t_CN, " inter=", r.t_inter, " orbits=", r.t_orbits, " stab=", r.t_stab, " ms\n");
  od;
end;
