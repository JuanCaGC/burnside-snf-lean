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

/-! ### The general dictionary agrees with B2's `φ` on every column -/

open SNFCert.Roadmap.CharBridge SNFCert.Roadmap.BridgeS3 in
theorem isListOf_Hk (h : Fin 4) : IsListOf BC.s3E (Hidx h) (Hk h) :=
  ⟨by revert h; decide +kernel, by revert h; decide +kernel, fun _ => Iff.rfl⟩

open SNFCert.Roadmap.CharBridge SNFCert.Roadmap.BridgeS3 in
theorem ch_eq_tc (c : Fin 5) : ch c = tc BC.s3E (Hidx (cH c)) (chrTab c) := by
  funext x
  have h6 := chrTab_isHom.1
  have hz : zeta 6 = ζ := by
    unfold zeta ζ
    norm_num
  simp only [tc, toCircle, h6, hz]
  by_cases hx : idx x ∈ Hidx (cH c)
  · have hx' : CharBridge.idx BC.s3E x ∈ Hidx (cH c) := hx
    simp [ch_apply, val, hx, hx']
    rfl
  · have hx' : ¬ CharBridge.idx BC.s3E x ∈ Hidx (cH c) := hx
    simp [ch_apply, val, hx, hx']

open SNFCert.Roadmap.BridgeS3 in
theorem exists_encode : ∀ j : Fin 11, ∃ s ∈ BC.s3E.tab.symbols 2,
    s.H = Hidx (hh j) ∧ s.Y = Hidx (hh j) ∧ s.β = (mmL j).map chrTab := by decide +kernel

open SNFCert.Roadmap.BridgeS3 in
theorem rel_phi (j : Fin 11) {s : SNFCert.BC.Sym} (hH : s.H = Hidx (hh j)) (hY : s.Y = Hidx (hh j))
    (hβ : s.β = (mmL j).map chrTab) : Rel BC.s3E 2 s (φ j) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hH]; exact isListOf_Hk _
  · rw [hY]; exact isListOf_Hk _
  · rw [hβ, hH, φ_β]
    show Multiset.map ch ((mmL j : List (Fin 5)) : Multiset (Fin 5)) = _
    rw [Multiset.map_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    rw [Function.comp_apply, ch_eq_tc, mm_hh j c hc]

/-- **Agreement with B2.**  The general bijection `symbolsEquiv` sends the model symbol of column `j` of
`BCModel 2 s3E` to exactly the abstract symbol `φ j` that B2 had built by hand (and `φeq` is therefore the
restriction of the general `symbolsEquiv`). -/
theorem symOfModel_eq_phi (j : Fin 11) :
    ∃ (s : SNFCert.BC.Sym) (hs : s ∈ BC.s3E.tab.symbols 2), s.H = BridgeS3.Hidx (BridgeS3.hh j) ∧
      symOfModel hs = BridgeS3.φ j := by
  obtain ⟨s, hs, hH, hY, hβ⟩ := exists_encode j
  exact ⟨s, hs, hH, rel_fun (symOfModel_rel hs) (rel_phi j hH hY hβ)⟩

end SNFCert.Roadmap.SymBridge

#print axioms SNFCert.Roadmap.SymBridge.natCard_sym_S3
#print axioms SNFCert.Roadmap.SymBridge.natCard_sym_C3
#print axioms SNFCert.Roadmap.SymBridge.symOfModel_eq_phi
