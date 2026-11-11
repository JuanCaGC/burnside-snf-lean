import SNFCert.Roadmap.BridgeGeneral
import SNFCert.BC.BC2S4
import SNFCert.BC.BC2C2S3
import SNFCert.BC.BC2A5

/-!
# `BC₂(G)` for the abstract group of the paper: `S₄`, `C₂ × S₃`, `A₅`

Each theorem below is one line: the general bridge (`BridgeGeneral.abstract_of_model`, `abstract_prime_of_model`)
applied to the kernel-checked computation of the executable model (`BC.BC2_S4`, `BC.BC2_C2S3`, `BC.BC2_A5`).
Nothing new is computed here.  The case `S₃` is `BridgeGeneral.BC2_S3_abstract_general`.

The abstract group is `FreeSym G n ⧸ relBC true` (`Roadmap/Thm52Rel.lean`, `Thm52Conj.lean`): the free abelian group
on the symbols `(H, Y, β)` modulo the relations (C), (V), (B2) of §4 of arXiv:2112.12801, with no enumeration of `G`.
`relBC false` is `BC′_n(G)` (relation (B2′) of §5 in place of (B2)).
-/

namespace SNFCert.AbstractExamples

open SNFCert SNFCert.BC SNFCert.Roadmap.Thm52 SNFCert.Roadmap.BridgeGeneral

/-- **REVIEW:** `BC₂(S₄) ≅ (ℤ/2)³` for the abstract group (paper §6, table).
`G = Equiv.Perm (Fin 4)`, `n = 2`; left side: symbols modulo (C), (V), (B2); right side: three copies of `ℤ/2`. -/
theorem BC2_S4_abstract :
    Nonempty ((FreeSym (Equiv.Perm (Fin 4)) 2 ⧸ (relBC true : Submodule ℤ (FreeSym (Equiv.Perm (Fin 4)) 2))) ≃+
      (Fin 3 → ZMod 2)) :=
  abstract_of_model s4E 2 BC2_S4

/-- **REVIEW:** `BC′₂(S₄) ≅ (ℤ/2)³` (same, with (B2′) in place of (B2); uses `theorem52`). -/
theorem BCprime2_S4_abstract :
    Nonempty ((FreeSym (Equiv.Perm (Fin 4)) 2 ⧸ (relBC false : Submodule ℤ (FreeSym (Equiv.Perm (Fin 4)) 2))) ≃+
      (Fin 3 → ZMod 2)) :=
  abstract_prime_of_model s4E 2 BC2_S4

/-- **REVIEW:** `BC₂(C₂ × S₃) ≅ (ℤ/2)⁵ × ℤ/4` for the abstract group (paper §6: `D₆ ≅ C₂ × S₃`).
`G = Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)` (the cyclic group of order 2 written multiplicatively, times `S₃`). -/
theorem BC2_C2S3_abstract :
    Nonempty ((FreeSym (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) 2 ⧸
        (relBC true : Submodule ℤ (FreeSym (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) 2))) ≃+
      ((Fin 5 → ZMod 2) × ZMod 4)) :=
  abstract_of_model c2s3E 2 BC2_C2S3

/-- **REVIEW:** `BC′₂(C₂ × S₃) ≅ (ℤ/2)⁵ × ℤ/4`. -/
theorem BCprime2_C2S3_abstract :
    Nonempty ((FreeSym (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) 2 ⧸
        (relBC false : Submodule ℤ (FreeSym (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) 2))) ≃+
      ((Fin 5 → ZMod 2) × ZMod 4)) :=
  abstract_prime_of_model c2s3E 2 BC2_C2S3

/-- **REVIEW:** `BC₂(A₅) ≅ (ℤ/2)³` for the abstract group (paper §6, table).
`G = alternatingGroup (Fin 5)` (Mathlib's `A₅`, a subgroup of `Equiv.Perm (Fin 5)` used as a group). -/
theorem BC2_A5_abstract :
    Nonempty ((FreeSym (alternatingGroup (Fin 5)) 2 ⧸
        (relBC true : Submodule ℤ (FreeSym (alternatingGroup (Fin 5)) 2))) ≃+ (Fin 3 → ZMod 2)) :=
  abstract_of_model a5E 2 BC2_A5

/-- **REVIEW:** `BC′₂(A₅) ≅ (ℤ/2)³`. -/
theorem BCprime2_A5_abstract :
    Nonempty ((FreeSym (alternatingGroup (Fin 5)) 2 ⧸
        (relBC false : Submodule ℤ (FreeSym (alternatingGroup (Fin 5)) 2))) ≃+ (Fin 3 → ZMod 2)) :=
  abstract_prime_of_model a5E 2 BC2_A5

end SNFCert.AbstractExamples

#print axioms SNFCert.AbstractExamples.BC2_S4_abstract
#print axioms SNFCert.AbstractExamples.BCprime2_S4_abstract
#print axioms SNFCert.AbstractExamples.BC2_C2S3_abstract
#print axioms SNFCert.AbstractExamples.BCprime2_C2S3_abstract
#print axioms SNFCert.AbstractExamples.BC2_A5_abstract
#print axioms SNFCert.AbstractExamples.BCprime2_A5_abstract
