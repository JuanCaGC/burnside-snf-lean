# R2 helper (UNTRUSTED, read-only use of the student's bc_structure.g):
#   gap -q -b dump_bcstructure.g   with  GROUPSPEC / OUTFILE set by `gap -c` prelude, see run_dump.sh
# Writes the output of BCStructure(G) as a plain-text file that shim_nooscar.jl can parse, and prints GAP timings.
Read(Concatenation(Directory_BC, "/bc_structure.g"));
# NMIN/NMAX (global, optional): if bound, call the *patched* BCStructure(G, NMIN, NMAX) (R2 patch 0006)
DumpStructure := function(G, file)
  local t, res, h, p, M, out;
  t := Runtime();
  if IsBound(NMIN) then res := BCStructure(G, NMIN, NMAX); else res := BCStructure(G); fi;
  t := Runtime() - t;
  out := OutputTextFile(file, false);
  SetPrintFormattingStatus(out, false);
  AppendTo(out, "GAP_MS ", t, "\n");
  AppendTo(out, "ORDER ", Size(G), "\n");
  if IsBound(NMIN) then AppendTo(out, "NRANGE ", NMIN, " ", NMAX, "\n"); fi;
  for h in res do
    AppendTo(out, "H ", JoinStringsWithSeparator(List(h.d, String), ","), " ", h.classsize, " ", h.Csize, " ", h.Nsize, "\n");
    for p in h.pairs do
      AppendTo(out, "P ", p.Ysize, " ", p.orbitsize, " ", p.stabsize, " ", Length(p.mats), "\n");
      for M in p.mats do
        AppendTo(out, "M ", JoinStringsWithSeparator(List(M, r -> JoinStringsWithSeparator(List(r, String), ",")), ";"), "\n");
      od;
    od;
  od;
  CloseStream(out);
  return t;
end;
