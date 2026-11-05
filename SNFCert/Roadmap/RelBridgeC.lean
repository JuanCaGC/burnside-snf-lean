import Mathlib
import SNFCert.Roadmap.RelBridgeBase
import SNFCert.Roadmap.Thm52Conj

/-!
# B6b-2, part 1 — relation (C): the model's conjugation rows are R7's conjugation relations

The model (`SNFCert/BC/Model.lean`, `GTab.relC`) has, for a symbol `s = (H, Y, β)` and **every** index `g ∈ G`
(decision D2), the row `s − s'` with

    s' = (conjSub g H, conjSub g Y, sortBy lexLt (β.map (conjChr g H)))          -- `Sym.conj T g s`

(`conjSub g H = sortNat (H.map (T.conj g))`, `conjChr g H b = (conjSub g H).map (fun h' => b(g⁻¹ h' g))`).
R7 (`Thm52Conj.lean`) has `Sym.conj γ t = (cSub γ t.H, cSub γ t.Y, t.β.map (cF γ))` and `relC = span {t − t^γ}`.

**Results (all PROVED, for an arbitrary `E : GroupEnum G` and arbitrary `n`):**

* `isListOf_conjSub`   : `conjSub (idx γ) H` is the sorted index list of the subgroup `γ H γ⁻¹ = cSub γ Hs`;
* `tc_conjChr`         : `toCircle (conjChr (idx γ) H b) = b^γ = cF γ (toCircle b)` (so `conjChr g H b ↔ b ∘ conj g⁻¹`);
* `relC_bridge`        : if `s ↔ t` then `Sym.conj T (idx γ) s` is again a model symbol and `↔ t.conj γ`;
* `relC_gens_eq`       : the set of (C)-rows of the model, read through `symbolsEquiv`, **equals** the generating set
  `{t − t^γ}` of R7's `relC` (one equation of sets; no column indices involved).
-/

namespace SNFCert.Roadmap.RelBridge

open SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SubgroupBridge SNFCert.Roadmap.SymBridge
open SNFCert.Roadmap.Thm52

section Conj

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {H : List ℕ} {Hs : Subgroup G} {n : ℕ}

/-- **REVIEW (C, subgroups).**  `GTab.conjSub (idx γ) H = sortNat (H.map (T.conj (idx γ)))` is the sorted index list
of the conjugate subgroup `γ Hs γ⁻¹` (`cSub γ Hs`, R7's `{x | γ⁻¹ x γ ∈ Hs}`):
duplicate free (`conj` is injective on indices), valid indices, and `x ∈ γ Hs γ⁻¹ ↔ idx x ∈ conjSub …`. -/
theorem isListOf_conjSub (hL : IsListOf E H Hs) (γ : G) :
    IsListOf E (E.tab.conjSub (idx E γ) H) (cSub γ Hs) := by
  have hmap : ∀ x (hx : x ∈ H), E.tab.conj (idx E γ) x = idx E (γ * E.els[x]'(hL.lt x hx) * γ⁻¹) :=
    fun x hx => conj_els E γ (hL.lt x hx)
  have hnd : (H.map (E.tab.conj (idx E γ))).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hL.nodup
    rw [hmap x hx, hmap y hy] at hxy
    have h1 := idx_inj E hxy
    have h2 : E.els[x]'(hL.lt x hx) = E.els[y]'(hL.lt y hy) := by
      simpa [mul_assoc] using h1
    have := congrArg (idx E) h2
    rwa [idx_els E x (hL.lt x hx), idx_els E y (hL.lt y hy)] at this
  refine ⟨sortNat_nodup hnd, fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((mem_sortNat _ _).mp hz)
    rw [hmap y hy]; exact idx_lt E _
  · unfold GTab.conjSub
    rw [mem_sortNat, List.mem_map, mem_cSub]
    constructor
    · intro hx
      refine ⟨idx E (γ⁻¹ * x * γ), (hL.mem_iff _).mp hx, ?_⟩
      rw [conj_idx]; congr 1; group
    · rintro ⟨y, hy, hyx⟩
      have hyl := hL.lt y hy
      rw [hmap y hy] at hyx
      have hxe : x = γ * E.els[y] * γ⁻¹ := (idx_inj E hyx).symm
      rw [hL.mem_iff, hxe]
      have : γ⁻¹ * (γ * E.els[y] * γ⁻¹) * γ = E.els[y] := by group
      rw [this, idx_els E y hyl]; exact hy

/-- The index list of the conjugate subgroup is strictly increasing (so it is the entry of `T.subgroups` that lists it). -/
theorem conjSub_sorted (hL : IsListOf E H Hs) (γ : G) : (E.tab.conjSub (idx E γ) H).Pairwise (· < ·) := by
  have h := (isListOf_conjSub hL γ).nodup
  unfold GTab.conjSub at h ⊢
  exact sortNat_pairwise_lt ((sortNat_perm _).nodup_iff.mp h)

omit [DecidableEq G] in
/-- `cF γ` keeps characters characters (of the conjugate subgroup). -/
theorem isChr_cF {b : G → Circle} (hb : IsChr Hs b) (γ : G) : IsChr (cSub γ Hs) (cF γ b) := by
  refine ⟨fun x hx => hb.1 _ (fun h => hx (mem_cSub.2 h)), fun x hx y hy => ?_⟩
  have e : γ⁻¹ * (x * y) * γ = (γ⁻¹ * x * γ) * (γ⁻¹ * y * γ) := by group
  simp only [cF_apply]
  rw [e]
  exact hb.2 _ (mem_cSub.1 hx) _ (mem_cSub.1 hy)

/-- **REVIEW (C, characters).**  `conjChr (idx γ) H b` (the model's `b^g`, the value list of `b(g⁻¹ h' g)` on `gHg⁻¹`) goes
under `toCircle` to R7's conjugate character `cF γ (toCircle b) = (x ↦ toCircle b (γ⁻¹ x γ))`. -/
theorem tc_conjChr (hL : IsListOf E H Hs) (γ : G) (b : Chr) :
    tc E (E.tab.conjSub (idx E γ) H) (E.tab.conjChr (idx E γ) H b) = cF γ (tc E H b) := by
  have hL' := isListOf_conjSub hL γ
  funext x
  have hmem : idx E x ∈ E.tab.conjSub (idx E γ) H ↔ idx E (γ⁻¹ * x * γ) ∈ H := by
    rw [← hL'.mem_iff, mem_cSub, hL.mem_iff]
  simp only [cF_apply, tc, toCircle]
  by_cases hx : idx E x ∈ E.tab.conjSub (idx E γ) H
  · have hx2 := hmem.mp hx
    rw [if_pos hx, if_pos hx2]
    unfold GTab.conjChr
    rw [CharBridge.val_map _ _ hx, inv_idx, conj_idx]
    congr 3
    group
  · rw [if_neg hx, if_neg (fun h => hx (hmem.mpr h))]

/-- `conjChr` of a model character of `H` is a model character of the conjugate subgroup. -/
theorem isHom_conjChr (hL : IsListOf E H Hs) (γ : G) {b : Chr}
    (hb : E.tab.isHom E.tab.exponent H b = true) :
    E.tab.isHom E.tab.exponent (E.tab.conjSub (idx E γ) H) (E.tab.conjChr (idx E γ) H b) = true := by
  have hD := exponent_pos E.tab
  obtain ⟨-, hlt, -⟩ := (isHom_iff _ _ _ _).mp hb
  refine isHom_of_tc (isListOf_conjSub hL γ) hD (by simp [GTab.conjChr]) (fun x hx => ?_) ?_
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact CharBridge.val_lt hD hlt H _
  · have := tc_conjChr hL γ b
    unfold tc at this
    rw [this]
    exact isChr_cF (toCircle_isChr hL hD hb) γ

/-- Every character occurring in a model symbol is a member of `T.chars D H`. -/
theorem symbol_chars {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) :
    ∀ b ∈ s.β, b ∈ E.tab.chars E.tab.exponent s.H := by
  obtain ⟨-, -, -, -, r, -, hβ, -⟩ := (mem_symbols_iff _ _ _).mp hs
  exact fun b hb => (nz_props (mem_msets _ _ _ hβ b hb)).1

/-- **Relation (C), one generator, symbol level.**  If the model symbol `s` corresponds to the abstract symbol `t`, then
for the element `γ ∈ G` (the model's `g = idx γ`) the conjugated model symbol `(gHg⁻¹, gYg⁻¹, β^g)` — exactly the
`s'` of `GTab.relC` — is again a model symbol, and it corresponds to R7's conjugate `t.conj γ = (γ t.H γ⁻¹, γ t.Y γ⁻¹, β^γ)`.
Hence the row `s − s'` of the model is, under `symbolsEquiv`, the generator `t − t^γ` of R7's `relC`. -/
theorem relC_bridge {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n)
    (h : SymBridge.Rel E n s t) (γ : G) :
    SNFCert.BC.Sym.conj E.tab (idx E γ) s ∈ E.tab.symbols n ∧
      SymBridge.Rel E n (SNFCert.BC.Sym.conj E.tab (idx E γ) s) (t.conj γ) := by
  have hchars := symbol_chars hs
  have hH := isListOf_conjSub h.1 γ
  have hY := isListOf_conjSub h.2.1 γ
  have key := transport (E := E) (n := n) (t' := t.conj γ) (l := s.β.map (E.tab.conjChr (idx E γ) s.H))
    hH hY (conjSub_sorted h.1 γ) (conjSub_sorted h.2.1 γ)
    (fun χ hχ => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hχ
      exact mem_chars_of_isHom hH (isHom_conjChr h.1 γ (isHom_of_mem_chars _ _ _ (hchars b hb))))
    (by
      show _ = t.β.map (cF γ)
      rw [h.2.2, Multiset.map_coe, List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun b hb => ?_)
      exact tc_conjChr h.1 γ b)
  exact key

/-- Every index of `G` is the index of an element. -/
theorem exists_idx_of_mem_elems {g : ℕ} (hg : g ∈ E.tab.elems) : ∃ γ : G, idx E γ = g := by
  have : g < E.els.length := by simpa [GTab.elems, GroupEnum.tab] using hg
  exact ⟨E.els[g], idx_els E g this⟩

theorem idx_mem_elems (γ : G) : idx E γ ∈ E.tab.elems := by
  simpa [GTab.elems, GroupEnum.tab] using idx_lt E γ

/-- The conjugated model symbol of any model symbol, for any `g ∈ T.elems`, is a model symbol. -/
theorem conj_mem {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) {g : ℕ} (hg : g ∈ E.tab.elems) :
    SNFCert.BC.Sym.conj E.tab g s ∈ E.tab.symbols n := by
  obtain ⟨t, ht⟩ := exists_rel hs
  obtain ⟨γ, rfl⟩ := exists_idx_of_mem_elems (E := E) hg
  exact (relC_bridge hs ht γ).1

/-- **(C) as an equality of sets of relations.**  The rows `s − s'` of the model (`s` a model symbol, `g ∈ T.elems`,
`s' = Sym.conj T g s`), read through `symbolsEquiv`, are exactly R7's generators `t − t^γ` (`t` an abstract symbol,
`γ ∈ G`) of `Thm52.relC`. -/
theorem relC_gens_eq :
    {x : Thm52.FreeSym G n | ∃ (s : {s // s ∈ E.tab.symbols n}) (g : ℕ) (hg : g ∈ E.tab.elems),
        x = Finsupp.single (symbolsEquiv E n s) 1 -
          Finsupp.single (symbolsEquiv E n ⟨SNFCert.BC.Sym.conj E.tab g s.1, conj_mem s.2 hg⟩) 1} =
    {x | ∃ (g : G) (t : Thm52.Sym G n), x = Finsupp.single t 1 - Finsupp.single (t.conj g) 1} := by
  ext x
  constructor
  · rintro ⟨s, g, hg, rfl⟩
    obtain ⟨γ, rfl⟩ := exists_idx_of_mem_elems (E := E) hg
    have h2 := (relC_bridge s.2 (symOfModel_rel s.2) γ).2
    refine ⟨γ, symbolsEquiv E n s, ?_⟩
    have : symbolsEquiv E n ⟨SNFCert.BC.Sym.conj E.tab (idx E γ) s.1, conj_mem s.2 hg⟩ =
        (symbolsEquiv E n s).conj γ :=
      rel_fun (symOfModel_rel (conj_mem s.2 hg)) h2
    rw [this]
  · rintro ⟨γ, t, rfl⟩
    obtain ⟨s, hs, hr⟩ := exists_model (E := E) t
    have h2 := (relC_bridge hs hr γ).2
    refine ⟨⟨s, hs⟩, idx E γ, idx_mem_elems γ, ?_⟩
    have e1 : symbolsEquiv E n ⟨s, hs⟩ = t := rel_fun (symOfModel_rel hs) hr
    have e2 : symbolsEquiv E n ⟨SNFCert.BC.Sym.conj E.tab (idx E γ) s, conj_mem hs (idx_mem_elems γ)⟩ =
        t.conj γ := rel_fun (symOfModel_rel (conj_mem hs (idx_mem_elems γ))) h2
    simp only [e1, e2]

end Conj

end SNFCert.Roadmap.RelBridge

#print axioms SNFCert.Roadmap.RelBridge.isListOf_conjSub
#print axioms SNFCert.Roadmap.RelBridge.tc_conjChr
#print axioms SNFCert.Roadmap.RelBridge.relC_bridge
#print axioms SNFCert.Roadmap.RelBridge.relC_gens_eq
