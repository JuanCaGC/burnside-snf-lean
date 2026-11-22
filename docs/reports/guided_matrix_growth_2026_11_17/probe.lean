import SNFCert.BC.Tests
open SNFCert SNFCert.BC
namespace GuidedGrowth
/-- REVIEW: all four elements of C₂×C₂, for an educational size comparison. -/
def v4els : List (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  [(1,1), (1,Multiplicative.ofAdd 1), (Multiplicative.ofAdd 1,1),
   (Multiplicative.ofAdd 1,Multiplicative.ofAdd 1)]
/-- REVIEW: a complete duplicate-free enumeration of C₂×C₂. -/
def v4E : GroupEnum (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  ⟨v4els, by decide +kernel, by decide +kernel⟩
def dumpSizes (label : String) (T : GTab) : IO Unit := do
  for n in ([1,2,3,4,5] : List Nat) do
    let syms := T.symbols n
    let rows := T.relationRows n
    IO.println s!"{label},order={T.size},n={n},rows={rows.length},cols={syms.length}"
#eval dumpSizes "C3" c3E.tab
#eval dumpSizes "C4" c4E.tab
#eval dumpSizes "V4" v4E.tab
#eval dumpSizes "S3" s3E.tab
end GuidedGrowth
