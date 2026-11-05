import Mathlib
import SNFCert.Roadmap.RelBridgeAssembly
import SNFCert.Roadmap.BridgeS3
import SNFCert.Roadmap.SymBridgeS3

/-!
# B6c, part 3 — the general bridge `BC_n(G)` (paper, R7) `≃` `BCModel n E` (executable model), for every enumerated finite group

**Chain, every link a theorem (see `docs/reports/B6c_assembly.md`):**

    FreeSym G n ⧸ relBC true   ──(Submodule.Quotient.equiv colEquiv, map_relBC_eq_rowSpan)──▶   BCModel n E
         ▲   `Thm52.Sym G n` ≃ `{s // s ∈ E.tab.symbols n}` (B6a `symbolsEquiv`), position in the list (B6b-1 `colEquiv`);
         ▲   `relBC true` = (C) ⊔ (V) ⊔ (4.1) ⊔ (4.2 with Θ₂)  ↔  rows of `relationRows`   (B6b-1, B6b-2, B6c `RelBridgeAssembly`)
    FreeSym G n ⧸ relBC true   ──(theorem52, R7)──▶   FreeSym G n ⧸ relBC false  (= `BC′_n(G)`)

* `abstractEquivGeneral E n : (FreeSym G n ⧸ relBC true) ≃ₗ[ℤ] BCModel n E`
* `bridge_general`           : `Nonempty ((FreeSym G n ⧸ relBC true) ≃+ BCModel n E)`
* `bridge_general_prime`     : `Nonempty (BCModel n E ≃+ (FreeSym G n ⧸ relBC false))`  (model ≃ `BC′_n(G)`, through R7's `theorem52`)
* `BCModel_enum_independent` : two enumerations of the same `G` give isomorphic models.
* `abstract_of_model`, `abstract_prime_of_model` : any isomorphism of the model with a known group (e.g. a Smith-normal-form certificate)
  transfers to the abstract `BC_n(G)` and to `BC′_n(G)`.
* Sanity on `S₃`, `n = 2`: `bridge_general_S3` (same statement as B2's `bridge_S3`), `BC2_S3_abstract_general` (`BC₂(S₃) ≅ ℤ/2`, now from
  the general bridge), sizes (11 columns, 26 rows), and `colEquiv_phi`: the general column of B2's hand-built symbol `φ j` is exactly `j`.
-/

namespace SNFCert.Roadmap.BridgeGeneral

open SNFCert SNFCert.BC SNFCert.Roadmap.Thm52 SNFCert.Roadmap.RelBridge

section General

variable {G : Type} [Group G] [DecidableEq G]

/-- **REVIEW (main theorem of Track B, linear form).**  For every finite group `G` enumerated by `E : GroupEnum G` and every `n`,
the abstract group `BC_n(G) = FreeSym G n ⧸ relBC true` of the paper (R7: symbols `(H, Y, β)` with `H` a Mathlib subgroup and
`β` a multiset of Circle-valued characters; relations (C), (V), (4.1), (4.2) with `Θ₂`) is isomorphic, as a `ℤ`-module,
to the executable model `BCModel n E` (the cokernel of the relation matrix of `E.tab.relationRows n`).
The isomorphism is induced by `colEquiv`: the abstract symbol `t` goes to the basis vector at the position of its model partner
in `E.tab.symbols n`. -/
noncomputable def abstractEquivGeneral (E : GroupEnum G) (n : ℕ) :
    (FreeSym G n ⧸ (relBC true : Submodule ℤ (FreeSym G n))) ≃ₗ[ℤ] BCModel n E :=
  Submodule.Quotient.equiv _ _ (colEquiv E n) map_relBC_eq_rowSpan

/-- **REVIEW (main theorem of Track B).**  `BC_n(G)` (paper/R7) `≃+` `BCModel n E`, for every `E : GroupEnum G` and every `n`
(`n = 0` included: both sides are the trivial group, the symbol sets being empty). -/
theorem bridge_general (E : GroupEnum G) (n : ℕ) :
    Nonempty ((FreeSym G n ⧸ (relBC true : Submodule ℤ (FreeSym G n))) ≃+ BCModel n E) :=
  ⟨(abstractEquivGeneral E n).toAddEquiv⟩

/-- The enumeration makes `G` finite, hence its subgroup lattice finite (R7's `theorem52` is stated with `[Fintype (Subgroup G)]`). -/
theorem finite_of_enum (E : GroupEnum G) : Nonempty (Fintype (Subgroup G)) := by
  have : Finite G := Finite.of_surjective (fun i : Fin E.els.length => E.els[i]) fun g => by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp (E.complete g)
    exact ⟨⟨i, hi⟩, h⟩
  exact ⟨Fintype.ofFinite _⟩

/-- **REVIEW (through R7's Theorem 5.2).**  The model is isomorphic to `BC′_n(G) = FreeSym G n ⧸ relBC false`
(relation (4.2) without `Θ₂`), because `theorem52 : BC_n(G) ≃ BC′_n(G)` (R7). -/
theorem bridge_general_prime (E : GroupEnum G) (n : ℕ) :
    Nonempty (BCModel n E ≃+ (FreeSym G n ⧸ (relBC false : Submodule ℤ (FreeSym G n)))) :=
  by
    obtain ⟨_⟩ := finite_of_enum E
    exact ⟨(abstractEquivGeneral E n).symm.toAddEquiv.trans theorem52.toAddEquiv⟩

/-- Any isomorphism of the model with a known group (e.g. read off a certified Smith normal form) is one of the abstract `BC_n(G)`. -/
theorem abstract_of_model (E : GroupEnum G) (n : ℕ) {T : Type} [AddCommGroup T]
    (h : Nonempty (BCModel n E ≃+ T)) :
    Nonempty ((FreeSym G n ⧸ (relBC true : Submodule ℤ (FreeSym G n))) ≃+ T) := by
  obtain ⟨e⟩ := h
  exact ⟨(abstractEquivGeneral E n).toAddEquiv.trans e⟩

/-- … and of the abstract `BC′_n(G)` (through `theorem52`). -/
theorem abstract_prime_of_model (E : GroupEnum G) (n : ℕ) {T : Type} [AddCommGroup T]
    (h : Nonempty (BCModel n E ≃+ T)) :
    Nonempty ((FreeSym G n ⧸ (relBC false : Submodule ℤ (FreeSym G n))) ≃+ T) := by
  obtain ⟨e⟩ := abstract_of_model E n h
  obtain ⟨_⟩ := finite_of_enum E
  exact ⟨theorem52.symm.toAddEquiv.trans e⟩

/-- **Independence of the enumeration (abstract isomorphism).**  Two enumerations `E, E'` of the same group `G` (i.e. two orderings of
its elements, giving different tables, symbol lists and relation matrices) present isomorphic groups: both are isomorphic to the abstract
`BC_n(G)`, which does not mention the enumeration.  This says the *group* is independent of the order; it says nothing about the matrices. -/
theorem BCModel_enum_independent (E E' : GroupEnum G) (n : ℕ) :
    Nonempty (BCModel n E ≃+ BCModel n E') := by
  obtain ⟨e⟩ := bridge_general E n
  obtain ⟨e'⟩ := bridge_general E' n
  exact ⟨e.symm.trans e'⟩

/-- The general equivalence maps the class of the abstract generator `single t 1` to the class of the standard basis vector of the
column of the model partner of `t` (this is the definition of the isomorphism, spelled out). -/
theorem abstractEquivGeneral_mk (E : GroupEnum G) (n : ℕ) (t : Thm52.Sym G n) :
    abstractEquivGeneral E n (Submodule.Quotient.mk (Finsupp.single t 1)) =
      Submodule.Quotient.mk (colEquiv E n (Finsupp.single t 1)) :=
  rfl

end General

/-! ## Sanity on `S₃`, `n = 2` -/

section S3

open SNFCert.Roadmap.BridgeS3

/-- The general theorem, instantiated at `S₃`, `n = 2`, has literally the statement of B2's `bridge_S3`. -/
theorem bridge_general_S3 :
    Nonempty ((FreeSym S3 2 ⧸ (relBC true : Submodule ℤ (FreeSym S3 2))) ≃+ BC.BCModel 2 BC.s3E) :=
  bridge_general BC.s3E 2

/-- `BC₂(S₃) ≅ ℤ/2` for the abstract group of the paper, obtained from the **general** bridge and the model's certificate
(`BC.BC2_S3`); it re-derives B2's `BC2_S3_abstract` without B2's `S₃`-specific assembly. -/
theorem BC2_S3_abstract_general :
    Nonempty ((FreeSym S3 2 ⧸ (relBC true : Submodule ℤ (FreeSym S3 2))) ≃+ ZMod 2) :=
  abstract_of_model BC.s3E 2 BC.BC2_S3

/-- … and `BC′₂(S₃) ≅ ℤ/2`. -/
theorem BCprime2_S3_abstract_general :
    Nonempty ((FreeSym S3 2 ⧸ (relBC false : Submodule ℤ (FreeSym S3 2))) ≃+ ZMod 2) :=
  abstract_prime_of_model BC.s3E 2 BC.BC2_S3

/-- Sizes: the general theory uses the same generating set (11 columns) and the same 26 rows as B2's `Fin 11`/`Fin 26` model. -/
theorem S3_sizes : (BC.s3E.tab.symbols 2).length = 11 ∧ (BC.s3E.tab.relationRows 2).length = 26 :=
  ⟨BC.S3_shape.2, BC.S3_shape.1⟩

/-- The general column of `encode j` (the model symbol B2 uses for column `j`) is `j`. -/
theorem colOf_encode : ∀ j : Fin 11, GTab.colOf (BC.s3E.tab.symbols 2) (encode j) = j.val := by decide +kernel

/-- **Agreement of the two column indexings.**  The general `colEquiv` sends B2's hand-built abstract symbol `φ j` to the basis
vector `e_j` — the same vector `fe` sends it to in B2.  So the general bridge and B2's `bridge_S3` use the same dictionary. -/
theorem colEquiv_phi (j : Fin 11) :
    colEquiv BC.s3E 2 (Finsupp.single (φ j) 1) =
      Pi.single (⟨j.val, by rw [S3_sizes.1]; exact j.2⟩ : Fin (BC.s3E.tab.symbols 2).length) 1 := by
  obtain ⟨s, hs, hH, hY, hβ⟩ := SNFCert.Roadmap.SymBridge.exists_encode j
  have hse : s = encode j := by
    cases s; simp only [encode] at *; simp_all
  have hrel := SNFCert.Roadmap.SymBridge.rel_phi j hH hY hβ
  rw [colEquiv_single hs hrel]
  congr 1
  exact Fin.ext (by simp only [hse]; exact colOf_encode j)

end S3

end SNFCert.Roadmap.BridgeGeneral

#print axioms SNFCert.Roadmap.BridgeGeneral.abstractEquivGeneral
#print axioms SNFCert.Roadmap.BridgeGeneral.bridge_general
#print axioms SNFCert.Roadmap.BridgeGeneral.bridge_general_prime
#print axioms SNFCert.Roadmap.BridgeGeneral.abstract_of_model
#print axioms SNFCert.Roadmap.BridgeGeneral.BCModel_enum_independent
#print axioms SNFCert.Roadmap.BridgeGeneral.abstract_prime_of_model
#print axioms SNFCert.Roadmap.BridgeGeneral.bridge_general_S3
#print axioms SNFCert.Roadmap.BridgeGeneral.BC2_S3_abstract_general
#print axioms SNFCert.Roadmap.BridgeGeneral.BCprime2_S3_abstract_general
#print axioms SNFCert.Roadmap.BridgeGeneral.colEquiv_phi
