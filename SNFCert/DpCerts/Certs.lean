import SNFCert.Cert.Cmd
import SNFCert.DpCerts.Formula

/-!
# Kernel-checked Smith certificates for the interior presentation `Q_p` (task Dp-certs)

For each prime `p` in the list below:

* `dp<p>_file` : `#snf_cert "certs/dp/dp<p>_interior.txt" strict` — the Smith certificate produced by `scripts/dp_interior.py`
  (Python, UNTRUSTED) is checked by the kernel; the statement is about the matrix READ FROM THE FILE;
* `dp<p>` : `FormulaStatement p ∧ divisibility chain` — the statement about the Lean definition `interiorMat p`
  (`Interior.lean`, REVIEW) and the paper's formula (`Formula.lean`, REVIEW): `Coker (interiorMat p) ≃+ ℤ^{predRank p} × Π ℤ/dᵢ`
  with `d = predTors p`.  The kernel proves (`decide +kernel`) that the file's matrix has the same entries as `interiorMat p`
  and that the dimensions are `numRows p × numGens p`; `coker_interior_of_rows` transports the isomorphism; the numbers
  `predRank p`, `predTors p` are matched with the certificate's free rank / invariant factors by definitional unfolding.

What these theorems say and do not say: they are about the PRESENTATION `Q_p` (generators `y_{a,b}`, relations (V), (B), see
`Interior.lean`).  That `Q_p = BC₂(D_p)` rests on Theorem 5.2 / Lemma 5.1 of the paper (both proved in the abstract in `Roadmap/`, but not applied to `D_p`) and is NOT proved here for general `D_p`;
and nothing here proves the formula for all `p`.
-/

set_option linter.style.longLine false
set_option linter.hashCommand false

open SNFCert SNFCert.DpCerts

/-! ## p = 5 -/

#snf_cert "certs/dp/dp5_interior.txt" strict as dp5_file

theorem dp5 : FormulaStatement 5 ∧ List.IsChain (· ∣ ·) (predTors 5) :=
  ⟨coker_interior_of_rows _ (by decide +kernel) (by decide +kernel) (by decide +kernel) dp5_file.1, dp5_file.2⟩

#print axioms dp5

/-! ## p = 7 -/

#snf_cert "certs/dp/dp7_interior.txt" strict as dp7_file

theorem dp7 : FormulaStatement 7 ∧ List.IsChain (· ∣ ·) (predTors 7) :=
  ⟨coker_interior_of_rows _ (by decide +kernel) (by decide +kernel) (by decide +kernel) dp7_file.1, dp7_file.2⟩

#print axioms dp7

/-! ## p = 11 -/

#snf_cert "certs/dp/dp11_interior.txt" strict as dp11_file

theorem dp11 : FormulaStatement 11 ∧ List.IsChain (· ∣ ·) (predTors 11) :=
  ⟨coker_interior_of_rows _ (by decide +kernel) (by decide +kernel) (by decide +kernel) dp11_file.1, dp11_file.2⟩

#print axioms dp11

/-! ## p = 13 -/

#snf_cert "certs/dp/dp13_interior.txt" strict as dp13_file

theorem dp13 : FormulaStatement 13 ∧ List.IsChain (· ∣ ·) (predTors 13) :=
  ⟨coker_interior_of_rows _ (by decide +kernel) (by decide +kernel) (by decide +kernel) dp13_file.1, dp13_file.2⟩

#print axioms dp13

/-! ## p = 17 -/

#snf_cert "certs/dp/dp17_interior.txt" strict as dp17_file

theorem dp17 : FormulaStatement 17 ∧ List.IsChain (· ∣ ·) (predTors 17) :=
  ⟨coker_interior_of_rows _ (by decide +kernel) (by decide +kernel) (by decide +kernel) dp17_file.1, dp17_file.2⟩

#print axioms dp17

/-! ## p = 19 -/

#snf_cert "certs/dp/dp19_interior.txt" strict as dp19_file

theorem dp19 : FormulaStatement 19 ∧ List.IsChain (· ∣ ·) (predTors 19) :=
  ⟨coker_interior_of_rows _ (by decide +kernel) (by decide +kernel) (by decide +kernel) dp19_file.1, dp19_file.2⟩

#print axioms dp19

/-! ## p = 23 -/

#snf_cert "certs/dp/dp23_interior.txt" strict as dp23_file

theorem dp23 : FormulaStatement 23 ∧ List.IsChain (· ∣ ·) (predTors 23) :=
  ⟨coker_interior_of_rows _ (by decide +kernel) (by decide +kernel) (by decide +kernel) dp23_file.1, dp23_file.2⟩

#print axioms dp23

/-! ## p = 29 -/

#snf_cert "certs/dp/dp29_interior.txt" strict as dp29_file

theorem dp29 : FormulaStatement 29 ∧ List.IsChain (· ∣ ·) (predTors 29) :=
  ⟨coker_interior_of_rows _ (by decide +kernel) (by decide +kernel) (by decide +kernel) dp29_file.1, dp29_file.2⟩

#print axioms dp29

/-! ## p = 31 -/

#snf_cert "certs/dp/dp31_interior.txt" strict as dp31_file

theorem dp31 : FormulaStatement 31 ∧ List.IsChain (· ∣ ·) (predTors 31) :=
  ⟨coker_interior_of_rows _ (by decide +kernel) (by decide +kernel) (by decide +kernel) dp31_file.1, dp31_file.2⟩

#print axioms dp31

