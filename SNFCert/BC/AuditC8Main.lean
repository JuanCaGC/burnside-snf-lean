import SNFCert.BC.AuditC8
import SNFCert.BC.Export

/-!
Task C8 driver (untrusted, only prints).  `lake env lean --run SNFCert/BC/AuditC8Main.lean GROUP n MODE`
GROUP ∈ S3 C3 C4 D5 S4 C2xS3 and the re-orderings S3a S3b C2xS3a C2xS3b S4a S4b C4a D5a (see AuditC8.lean).
MODE = symbols | matrix | facts | range | tab | labels
 * facts : |G|, exponent D, #subgroups, #abelian subgroups, `charsCountOK`, #chars of each abelian subgroup
 * range : `rowsInRangeOK` (no column index outside the symbol list), symbols pairwise distinct, `thetaEquivOK`
 * tab   : the multiplication table (one row per line) and the labels, for an independent check in Python
-/

open SNFCert.BC SNFCert

def getGroup (name : String) : IO (GTab × List (List ℕ)) :=
  match name with
  | "S3" => pure (s3E.tab, s3Labels)
  | "S3a" => pure (s3Ea.tab, reorderLabels s3Labels σS3a)
  | "S3b" => pure (s3Eb.tab, reorderLabels s3Labels σS3b)
  | "C3" => pure (c3E.tab, c3Labels)
  | "C4" => pure (c4E.tab, [])
  | "C4a" => pure (c4Ea.tab, [])
  | "D5" => pure (d5E.tab, [])
  | "D5a" => pure (d5Ea.tab, [])
  | "S4" => pure (s4E.tab, s4Labels)
  | "S4a" => pure (s4Ea.tab, reorderLabels s4Labels σS4a)
  | "S4b" => pure (s4Eb.tab, reorderLabels s4Labels σS4b)
  | "C2xS3" => pure (c2s3E.tab, c2s3Labels)
  | "C2xS3a" => pure (c2s3Ea.tab, reorderLabels c2s3Labels σC2S3a)
  | "C3xC3" => pure (c3c3E.tab, c3c3Labels)
  | "C2xC4" => pure (c2c4E.tab, c2c4Labels)
  | "C2xS3b" => pure (c2s3Eb.tab, reorderLabels c2s3Labels σC2S3b)
  | _ => throw (IO.userError s!"unknown group {name}")

def main (args : List String) : IO UInt32 := do
  let name := args.getD 0 "S3"
  let n := (args.getD 1 "2").toNat!
  let mode := args.getD 2 "symbols"
  let (T, labels) ← getGroup name
  match mode with
  | "symbols" =>
    IO.println s!"# {name} n={n} symbols={(T.symbols n).length}"
    for l in symbolLines T n labels do IO.println l
  | "matrix" => IO.println (relationText T n)
  | "facts" =>
    let subs := T.subgroups
    let ab := subs.filter T.isAbelian
    IO.println s!"{name}: |G|={T.size} D={T.exponent} #subgroups={subs.length} #abelian={ab.length} \
      charsCountOK={charsCountOK T} isGroupTable={isGroupTable T} \
      #chars(abelian, by subgroup order)={ab.map fun H => ((T.chars T.exponent H).length, H.length)}"
  | "range" =>
    let syms := T.symbols n
    let distinct := (uniq syms).length == syms.length
    IO.println s!"{name} n={n}: #symbols={syms.length} distinct={distinct} rowsInRangeOK={rowsInRangeOK T n} \
      thetaEquivOK={thetaEquivOK T n}"
  | "tab" =>
    for r in T.tab do IO.println (spaced r)
    IO.println "labels"
    for l in labels do IO.println (spaced l)
  | _ => throw (IO.userError "mode must be symbols|matrix|facts|range|tab")
  return 0
