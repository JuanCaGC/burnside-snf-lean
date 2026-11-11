import SNFCert.Sparse.Soundness
import SNFCert.PresentedLattice

/-! Audit-only examples: rectangular/empty shapes, signs, non-Smith diagonal,
and malformed sparse rows. These do not change production definitions. -/
open SNFCert SNFCert.Sparse

/-- REVIEW: audit witness with no relations and three generators, hence three free factors. -/
def emptyRows : Certificate 0 3 where
  A := 0; U := 1; V := 1; D := 0; Uinv := 1; Vinv := 1
example : emptyRows.check = true := by decide +kernel
example : freeRank (diagEntry emptyRows.D) = 3 := by decide +kernel
example : torsionInvariants (diagEntry emptyRows.D) = [] := by decide +kernel

/-- REVIEW: audit witness with three empty relations and no generators. -/
def emptyColumns : Certificate 3 0 where
  A := 0; U := 1; V := 1; D := 0; Uinv := 1; Vinv := 1
example : emptyColumns.check = true := by decide +kernel
example : freeRank (diagEntry emptyColumns.D) = 0 := by decide +kernel

/-- REVIEW: a signed diagonal with coprime nonunit entries and a trailing free generator;
it diagonalizes a presentation but is not a Smith divisibility chain. -/
def signedRect : Certificate 3 4 where
  A := toMat 3 4 [[-1,0,0,0],[0,-2,0,0],[0,0,3,0]]
  U := 1; V := 1
  D := toMat 3 4 [[-1,0,0,0],[0,-2,0,0],[0,0,3,0]]
  Uinv := 1; Vinv := 1
example : signedRect.check = true := by decide +kernel
example : signedRect.checkSmith = false := by decide +kernel
example : freeRank (diagEntry signedRect.D) = 1 := by decide +kernel
example : torsionInvariants (diagEntry signedRect.D) = [2,3] := by decide +kernel

example : SparseMat.WF 1 2 [[(0,1),(0,2)]] = false := by decide +kernel
example : SparseMat.WF 1 2 [[(1,1),(0,2)]] = false := by decide +kernel
example : SparseMat.WF 1 2 [[(2,1)]] = false := by decide +kernel
example : SparseMat.WF 1 2 [[(0,0)]] = false := by decide +kernel
example : SparseMat.toMat 1 2 [[(0,1),(0,2)]] 0 0 = 3 := by decide +kernel
example : SNFCert.toMat 1 2 [[7]] 0 1 = 0 := by decide +kernel
example : WF 1 2 [[7]] = false := by decide +kernel

#print axioms Certificate.sound
#print axioms SparseCertificate.sound
#print axioms rowLattice_dropTrivialRows
