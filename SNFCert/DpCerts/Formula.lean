import SNFCert.DpCerts.Interior

/-!
# The formula of the paper for `BC₂(D_p)` as a Lean statement (task Dp-certs)
-/

namespace SNFCert
namespace DpCerts

/-- REVIEW: the rank of the free part in the formula of Tschinkel–Yang–Zhang §6.2 (stated there as suggested by computer
experiments, for primes `p ≥ 5`): `(p−5)(p−7)/24`.  Natural-number division; the quotient is exact for primes `p ≥ 5` (for such `p`,
`(p−5)(p−7) ≡ 0 (mod 24)`; the kernel checks the instances used in `Certs.lean`). -/
def predRank (p : ℕ) : ℕ := (p - 5) * (p - 7) / 24

/-- REVIEW: the torsion of the formula `(ℤ/2)^{(p−3)/2} × ℤ/((p²−1)/12)` as the list of invariant factors (a divisibility chain, the
form that `torsionInvariants` and `#snf_cert … strict` produce).  With `k = (p−3)/2` and `m = (p²−1)/12`: if `m` is even the group is
literally `(ℤ/2)^k × ℤ/m`, i.e. the chain `[2,…,2,m]` with `k` twos; if `m` is odd, `ℤ/2 × ℤ/m ≅ ℤ/2m` (Chinese remainder theorem), i.e.
the chain `[2,…,2,2m]` with `k − 1` twos.  (The isomorphism between the two descriptions is standard algebra and is NOT formalised
here; only the invariant-factor form is stated.) -/
def predTors (p : ℕ) : List ℕ :=
  if (p * p - 1) / 12 % 2 = 0 then List.replicate ((p - 3) / 2) 2 ++ [(p * p - 1) / 12]
  else List.replicate ((p - 3) / 2 - 1) 2 ++ [2 * ((p * p - 1) / 12)]

/-- REVIEW: the statement "the formula holds for the presentation `Q_p`", with the free rank `predRank p` and the
torsion `predTors p` of the formula above.  The proof of an instance (`Certs.lean`) is by the kernel-checked Smith certificate. -/
def FormulaStatement (p : ℕ) : Prop :=
  Nonempty (Coker (interiorMat p) ≃+ (Fin (predRank p) → ℤ) × Π i : Fin (predTors p).length, ZMod ((predTors p).get i))

example : predRank 5 = 0 ∧ predTors 5 = [2, 2] := by decide +kernel
example : predRank 7 = 0 ∧ predTors 7 = [2, 2, 4] := by decide +kernel
example : predRank 11 = 1 ∧ predTors 11 = [2, 2, 2, 2, 10] := by decide +kernel
example : predRank 13 = 2 ∧ predTors 13 = [2, 2, 2, 2, 2, 14] := by decide +kernel

end DpCerts
end SNFCert
