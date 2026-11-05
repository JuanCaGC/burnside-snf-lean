import Mathlib
import SNFCert.Roadmap.SymBridge2
import SNFCert.Roadmap.BridgeS3

/-!
# B6a, part 3 — sanity checks of the general bijection on `S₃` and `C₃`

* `s3_symbols_length`, `c3_symbols_length` : kernel-checked sizes of the model's symbol lists for `n = 2`.
* `natCard_sym_S3`, `natCard_sym_C3` : the general cardinality theorem `card_symbols` then gives `Nat.card (Sym G 2)`.
* `natCard_sym_S3_B2` : agreement with B2's *finite-computation* bijection `φeq : Fin 11 ≃ Sym S₃ 2`.
-/

namespace SNFCert.Roadmap.SymBridge

open SNFCert.BC SNFCert.Roadmap.Thm52

theorem s3_symbols_length : (s3E.tab.symbols 2).length = 11 := by decide +kernel

theorem c3_symbols_length : (c3E.tab.symbols 2).length = 5 := by decide +kernel

/-- `|Sym S₃ 2| = 11`, from the *general* theorem. -/
theorem natCard_sym_S3 : Nat.card (Thm52.Sym (Equiv.Perm (Fin 3)) 2) = 11 := by
  rw [← card_symbols s3E 2, s3_symbols_length]

/-- `|Sym C₃ 2| = 5`, from the general theorem. -/
theorem natCard_sym_C3 : Nat.card (Thm52.Sym (Multiplicative (ZMod 3)) 2) = 5 := by
  rw [← card_symbols c3E 2, c3_symbols_length]

/-- Same number as B2's bijection `Fin 11 ≃ Sym S₃ 2`. -/
theorem natCard_sym_S3_B2 : Nat.card (BridgeS3.ASym) = 11 := by
  rw [← Nat.card_congr BridgeS3.φeq]; simp

end SNFCert.Roadmap.SymBridge

#print axioms SNFCert.Roadmap.SymBridge.natCard_sym_S3
#print axioms SNFCert.Roadmap.SymBridge.natCard_sym_C3
