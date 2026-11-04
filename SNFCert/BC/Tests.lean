import SNFCert.BC.Groups
import SNFCert.BC.Model

/-!
# Kernel-checked sanity tests of the model (task C2, Step C)

These are tests, not part of the definition: they check that the computed objects have the
expected size, and that the table really is a group table.
-/

namespace SNFCert.BC

open SNFCert

/-- `T` is the table of a group: closed, associative, identity, inverses. -/
def isGroupTable (T : GTab) : Bool :=
  T.elems.all (fun a => T.elems.all fun b => decide (T.mul a b < T.size)) &&
  T.elems.all (fun a => T.elems.all fun b => T.elems.all fun c =>
    T.mul (T.mul a b) c == T.mul a (T.mul b c)) &&
  T.elems.all (fun a => T.mul T.one a == a && T.mul a T.one == a && T.mul a (T.inv a) == T.one)

/-- Every abelian subgroup `H` has exactly `|H|` characters. -/
def charsCountOK (T : GTab) : Bool :=
  (T.subgroups.filter T.isAbelian).all fun H => (T.chars T.exponent H).length == H.length

/-- The two descriptions of the `Θ₂` condition agree (spec §1): `b_k ∈ ⟨δ⟩` for some `k`
iff the restriction of `β` to `ker δ` has a zero entry.  Checked for all symbols and pairs. -/
def thetaEquivOK (T : GTab) (n : ℕ) : Bool :=
  let D := T.exponent
  (T.symbols n).all fun s =>
    (List.range s.β.length).all fun i => (List.range s.β.length).all fun j =>
      if i < j ∧ s.β.getD i [] != s.β.getD j [] then
        let δ := csub D (s.β.getD i []) (s.β.getD j [])
        let Hbar := s.H.filter fun x => Chr.val s.H δ x == 0
        let viaSpan := s.β.any (charSpan D s.H [δ]).contains
        let viaRestr := s.β.any fun b => GTab.restrictChr s.H Hbar b == czero Hbar
        viaSpan == viaRestr
      else true

/-- All column indices of all rows are valid. -/
def rowsInRangeOK (T : GTab) (n : ℕ) : Bool :=
  (T.relationRows n).all (SparseRow.inRange (T.symbols n).length)

/-! ### S₃ -/
theorem s3_group : isGroupTable s3E.tab = true := by decide +kernel
theorem s3_subgroups : s3E.tab.subgroups.length = 6 := by decide +kernel
theorem s3_chars : charsCountOK s3E.tab = true := by decide +kernel
theorem s3_symbols2 : (s3E.tab.symbols 2).length = 11 := by decide +kernel
theorem s3_symbols3 : (s3E.tab.symbols 3).length = 18 := by decide +kernel
theorem s3_theta2 : thetaEquivOK s3E.tab 2 = true := by decide +kernel
theorem s3_theta3 : thetaEquivOK s3E.tab 3 = true := by decide +kernel
theorem s3_inRange2 : rowsInRangeOK s3E.tab 2 = true := by decide +kernel
theorem s3_inRange3 : rowsInRangeOK s3E.tab 3 = true := by decide +kernel

/-! ### C₃ -/
theorem c3_group : isGroupTable c3E.tab = true := by decide +kernel
theorem c3_chars : charsCountOK c3E.tab = true := by decide +kernel
theorem c3_symbols2 : (c3E.tab.symbols 2).length = 5 := by decide +kernel
theorem c3_symbols3 : (c3E.tab.symbols 3).length = 9 := by decide +kernel
theorem c3_inRange2 : rowsInRangeOK c3E.tab 2 = true := by decide +kernel

/-! ### C₄ and D₅ (counts from the spec table; no oracle file) -/
theorem c4_group : isGroupTable c4E.tab = true := by decide +kernel
theorem c4_symbols2 : (c4E.tab.symbols 2).length = 11 := by decide +kernel
theorem d5_group : isGroupTable d5E.tab = true := by decide +kernel
theorem d5_chars : charsCountOK d5E.tab = true := by decide +kernel
theorem d5_symbols2 : (d5E.tab.symbols 2).length = 24 := by decide +kernel

end SNFCert.BC
