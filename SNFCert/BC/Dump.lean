import SNFCert.BC.Export
import SNFCert.BC.Groups
import SNFCert.BC.GroupsS4C2S3

/-! Command line dump: `lake env lean --run SNFCert/BC/Dump.lean S3 2 [symbols|matrix]`. -/

open SNFCert.BC

def main (args : List String) : IO UInt32 := do
  let name := args.getD 0 "S3"
  let n := (args.getD 1 "2").toNat!
  let mode := args.getD 2 "symbols"
  let (T, labels) : GTab × List (List ℕ) ← match name with
    | "S3" => pure (s3E.tab, s3Labels)
    | "C3" => pure (c3E.tab, c3Labels)
    | "C4" => pure (c4E.tab, [])
    | "D5" => pure (d5E.tab, [])
    | "S4" => pure (s4E.tab, s4Labels)
    | "C2xS3" => pure (c2s3E.tab, c2s3Labels)
    | _ => throw (IO.userError s!"unknown group {name}")
  unless labels.isEmpty || labelsSorted labels do throw (IO.userError "labels are not sorted")
  match mode with
  | "symbols" =>
    if labels.isEmpty then throw (IO.userError s!"no labels for {name}: symbols mode unavailable")
    IO.println s!"# Lean model: BC_{n}({name}) symbols={(T.symbols n).length} D={T.exponent}"
    for l in symbolLines T n labels do IO.println l
  | "count" => IO.println s!"{name} n={n}: symbols={(T.symbols n).length} rows={(T.relationRows n).length}"
  | "matrix" => IO.println (relationText T n)
  | _ => throw (IO.userError "mode must be symbols|matrix|count")
  return 0
