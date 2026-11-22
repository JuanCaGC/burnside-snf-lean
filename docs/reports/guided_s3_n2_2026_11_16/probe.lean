import SNFCert.BC.BC2S3
open SNFCert SNFCert.BC
-- Educational read-only trace, outside production imports.
#eval (s3E.els.map fun p => (List.finRange 3).map fun i => (p i).val)
#eval do
  let T := s3E.tab
  let syms := T.symbols 2
  for (s, j) in syms.zipIdx do
    IO.println s!"SYMBOL {j}: {repr (s.H, s.Y, s.β)}"
    for (r, g) in (T.relC syms s).zipIdx do
      if !(r.normalize.isEmpty) then
        IO.println s!"ROW C symbol={j} g={g}: {repr (r.dense syms.length)}"
    for r in GTab.relV T.exponent syms s do
      IO.println s!"ROW V symbol={j}: {repr (r.dense syms.length)}"
    for r in GTab.relB2 T.exponent syms s do
      IO.println s!"ROW B2 symbol={j}: {repr (r.dense syms.length)}"
example : denseRows 11 (s3E.tab.relationRows 2) = Data.BCModelS3.A := by
  decide +kernel
