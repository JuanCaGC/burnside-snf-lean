import Mathlib
import SNFCert.Roadmap.Mobius

/-!
# R4 roadmap skeleton — statements ONLY (contain `sorry`; NOT imported by `SNFCert.lean`, NOT part of the build)

Purpose: the statements of the lemmas needed for "Theorem 5.2 ⇔ the direct definition" (paper arXiv:2112.12801 §5)
are type-checked here so that the roadmap in `docs/reports/R4_formal_roadmap.md` does not contain ill-typed
pseudo-Lean.  Every `sorry` below is a TODO of the roadmap, not a claim.  Definitions marked `-- REVIEW` would need the
student's review if they were ever moved into `SNFCert/`.

Check with:  `lake env lean experiments/R4/RoadmapSkeleton.lean`  (expects only `sorry` warnings).
-/

open Finset IncidenceAlgebra SNFCert.Roadmap

namespace R4

open scoped Classical
noncomputable section

variable (G : Type) [Group G] [Fintype G] (n : ℕ)

/-- Characters of a subgroup, written additively (`0` = trivial character). -/
abbrev Ch (H : Subgroup G) : Type := Additive (H →* Circle)

/-- Restriction `H^∨ → H'^∨` along `H' ≤ H`. -/
def Ch.restrict {H H' : Subgroup G} (h : H' ≤ H) : Ch G H →+ Ch G H' :=
  sorry -- f ↦ f.comp (Subgroup.inclusion h)

/-- **REVIEW** — a symbol `(H, Y, β)` of `SC_n(G)` (paper §4): `H` abelian, `H ≤ Y ≤ Z_G(H)`, `β` a multiset of
`1..n` nonzero characters of `H` generating `H^∨`.  (`β` is a `Multiset`: relation (O) is built in.) -/
structure Sym where
  H : Subgroup G
  Y : Subgroup G
  hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a
  hHY : H ≤ Y
  hY : Y ≤ Subgroup.centralizer (H : Set G)
  β : Multiset (Ch G H)
  hcard : 1 ≤ Multiset.card β ∧ Multiset.card β ≤ n
  hnz : ∀ b ∈ β, b ≠ 0
  hgen : AddSubgroup.closure (β.toFinset : Set (Ch G H)) = ⊤

variable {G n}

/-- **REVIEW** — the order on symbols of paper §5.4: `s' ≤ s` iff `Y' = Y`, `H' ≤ H` and `β' = β|_{H'}`.
(The zero convention "if `β|_{H'}` has a zero the symbol is 0" is built in: only genuine symbols are elements.) -/
instance : PartialOrder (Sym G n) := sorry

/-- (L3a) The set of symbols is finite (needed for `Finset.Iic`, sums over `Iic s`). -/
instance : Fintype (Sym G n) := sorry

/-- (L3b) The interval `[s', s]` of symbols is order-isomorphic to the interval `[H', H]` of subgroups.
This is the claim of §5.4 ("the intervals are isomorphic to intervals in `𝓗`"). -/
def symIccIso (s' s : Sym G n) (h : s' ≤ s) :
    Set.Icc s' s ≃o Set.Icc s'.H s.H := sorry

/-- (L3c) With the interval isomorphism, `μ` of the symbol poset is `μ` of the subgroup lattice of `H`.
(Uses `SNFCert.Roadmap.mu_map`, already proved, plus the subgroup-lattice instance.) -/
theorem mu_symbol_eq [LocallyFiniteOrder (Sym G n)] [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Sym G n)]
    [DecidableEq (Subgroup G)] (s' s : Sym G n) (h : s' ≤ s) :
    mu ℤ s' s = mu ℤ s'.H s.H := sorry

/-! ### Ψ, Φ on `SC_n(G)` and their inverse property (L4) — reduces to `SNFCert.Roadmap.phi_psi/psi_phi` -/

variable [DecidableEq (Sym G n)] [LocallyFiniteOrder (Sym G n)]

/-- **REVIEW** — paper §5.4, `Ψ((H,Y,β)) = ∑_{H' ≤ H} (H',Y,β|_{H'})` on the free module `SC_n(G)`. -/
def Psi : (Sym G n →₀ ℤ) →ₗ[ℤ] (Sym G n →₀ ℤ) :=
  sorry -- intended: `Finsupp.lift`/`lsum` of  s ↦ ∑ s' ∈ Iic s, single s' 1

/-- **REVIEW** — `Φ((H,Y,β)) = ∑_{H' ≤ H} μ(H',H) (H',Y,β|_{H'})`. -/
def Phi : (Sym G n →₀ ℤ) →ₗ[ℤ] (Sym G n →₀ ℤ) := sorry

theorem Psi_Phi : Psi (G := G) (n := n) ∘ₗ Phi = LinearMap.id := sorry
theorem Phi_Psi : Phi (G := G) (n := n) ∘ₗ Psi = LinearMap.id := sorry

/-! ### Relations (L5): (C), (V), (B2), (B2′), and the quotients -/

/-- Conjugation of symbols by `g` (paper (C)): `(H,Y,β) ↦ (gHg⁻¹, gYg⁻¹, β^g)`. -/
def Sym.conj (g : G) (s : Sym G n) : Sym G n := sorry

/-- **REVIEW** — the (B2) relations (4.1), (4.2) including `Θ₂ = (H̄, Y, β|_{H̄})` as elements of `SC_n(G)`. -/
def B2Rel : (Sym G n →₀ ℤ) → Prop := sorry

/-- Elements of `SC_n(G)` imposed to be `0` / equalities, as generators of the relation submodule. -/
inductive RelBC : (Sym G n →₀ ℤ) → Prop
  | C (g : G) (s : Sym G n) : RelBC (Finsupp.single s 1 - Finsupp.single (s.conj g) 1)
  | V (s : Sym G n) (hv : ∃ b ∈ s.β, ∃ b' ∈ s.β.erase b, b + b' = 0) : RelBC (Finsupp.single s 1)
  | B2 (x : Sym G n →₀ ℤ) (hx : B2Rel x) : RelBC x  -- (4.1)/(4.2), see Model.lean `relB2`, with Θ₂

def relBC : Submodule ℤ (Sym G n →₀ ℤ) := Submodule.span ℤ {x | RelBC x}
def relBC' : Submodule ℤ (Sym G n →₀ ℤ) := sorry -- same with (B2′): no Θ₂ term

abbrev BC := (Sym G n →₀ ℤ) ⧸ (relBC : Submodule ℤ (Sym G n →₀ ℤ))
abbrev BC' := (Sym G n →₀ ℤ) ⧸ (relBC' : Submodule ℤ (Sym G n →₀ ℤ))

/-! ### Ψ, Φ descend (L6, L7) and the isomorphism (L8) -/

/-- (L6) `Ψ` maps the relations of `BC` into those of `BC′`.  Needs *Lemma B*:
`b|_{ker δ} = 0 ↔ b ∈ ⟨δ⟩` for characters of a finite abelian group. -/
theorem Psi_maps_rel : (relBC (G := G) (n := n)).map Psi ≤ relBC' := sorry

/-- (L7) `Φ` maps the relations of `BC′` into those of `BC`.  Uses Lemma 2.1 (`lemma_2_1`, proved) and `mu_symbol_eq`. -/
theorem Phi_maps_rel : (relBC' (G := G) (n := n)).map Phi ≤ relBC := sorry

/-- (L8) **Theorem 5.2, first half:** `Ψ` induces an isomorphism `BC_n(G) ≃ BC′_n(G)` with inverse `Φ`. -/
def theorem52 : BC (G := G) (n := n) ≃+ BC' (G := G) (n := n) := sorry

/-! ### Lemma B (needed by L6 and L7) -/

/-- For characters `b, δ` of a finite abelian group `H`: `b` vanishes on `ker δ` iff `b ∈ ⟨δ⟩` (cyclic subgroup of `H^∨`). -/
theorem lemmaB {H : Type} [CommGroup H] [Finite H] (b δ : Additive (H →* Circle)) :
    (∀ h : H, δ.toMul h = 1 → b.toMul h = 1) ↔ b ∈ AddSubgroup.zmultiples δ := sorry

end

end R4
