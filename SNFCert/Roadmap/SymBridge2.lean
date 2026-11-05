import Mathlib
import SNFCert.Roadmap.SymBridge

/-!
# B6a, part 2 — the dictionary `symOfModel` and the bijection `symbolsEquiv`

For an arbitrary enumerated finite group `E : GroupEnum G` and any `n`, the symbols `(H, Y, β)` of the model
(`E.tab.symbols n`, `SNFCert/BC/Model.lean`) are in bijection with R7's abstract symbols `Thm52.Sym G n`
(`SNFCert/Roadmap/Thm52Sym.lean`) through the dictionary

* `H` (sorted index list)  ↦  the Lean subgroup it lists (`IsListOf`, B3/B4);
* `Y`                      ↦  likewise;
* `β` (sorted list of value lists)  ↦  the multiset `{toCircle χ | χ ∈ β}` of Circle-valued characters (B3).
-/

namespace SNFCert.Roadmap.SymBridge

open SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SubgroupBridge SNFCert.Roadmap.Thm52

section Dict

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}

/-- **REVIEW — the dictionary, as a relation.**  The model symbol `s = (H, Y, β)` *corresponds to* the abstract
symbol `t = (t.H, t.Y, t.β)` iff, line by line:
* `IsListOf E s.H t.H`  : the index list `s.H` is the subgroup `t.H` of `G` (B3's `IsListOf`: duplicate free, valid
  indices, `g ∈ t.H ↔ idx g ∈ s.H`);
* `IsListOf E s.Y t.Y`  : same for `Y`;
* `t.β = {toCircle χ | χ ∈ s.β}` : the abstract multiset of Circle-valued characters (extended by `1` off `H`, R7's
  `IsChr`) is the image of the model's list of `ℤ/D`-valued characters under `toCircle` (`D = T.exponent`).
That `H ≤ Y ≤ Z(H)`, `H` abelian `≠ 1`, `1 ≤ |β| ≤ n`, `β` generating, all characters nonzero are *fields* of the abstract
symbol on one side and conditions of `symbols` on the other is the content of `exists_rel`/`exists_model`. -/
def Rel (E : GroupEnum G) (n : ℕ) (s : SNFCert.BC.Sym) (t : Thm52.Sym G n) : Prop :=
  IsListOf E s.H t.H ∧ IsListOf E s.Y t.Y ∧
    t.β = ((s.β.map (tc E s.H) : List (G → Circle)) : Multiset (G → Circle))

theorem tc_czero (E : GroupEnum G) (H : List ℕ) : tc E H (czero H) = 1 := toCircle_czero E _ H

theorem isChr_one {Hs : Subgroup G} {b : G → Circle} (hb : IsChr Hs b) : b 1 = 1 := by
  have h := hb.2 1 Hs.one_mem 1 Hs.one_mem
  rw [mul_one] at h
  exact mul_left_cancel (a := b 1) (by rw [mul_one]; exact h.symm)

theorem nz_props {T : GTab} {D : ℕ} {H : List ℕ} {b : Chr}
    (h : b ∈ (T.chars D H).filter fun c => c != czero H) : b ∈ T.chars D H ∧ b ≠ czero H := by
  rw [List.mem_filter] at h
  exact ⟨h.1, by simpa using h.2⟩

theorem nz_sorted (T : GTab) (D : ℕ) (H : List ℕ) :
    ((T.chars D H).filter fun c => c != czero H).Pairwise LtC :=
  (chars_sorted T D H).filter _

/-- Every model symbol corresponds to an abstract symbol. -/
theorem exists_rel {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) : ∃ t : Thm52.Sym G n, Rel E n s t := by
  obtain ⟨hH, hne, hab, hY, r, hr, hβ, hg⟩ := (mem_symbols_iff _ _ _).mp hs
  obtain ⟨Hs, hLH⟩ := exists_subgroup_of_mem_subgroups E hH
  obtain ⟨hYsub, hYH, hYc⟩ := (mem_ysOf _ _ _).mp hY
  obtain ⟨Ys, hLY⟩ := exists_subgroup_of_mem_subgroups E hYsub
  have hD := exponent_pos E.tab
  have hβmem : ∀ b ∈ s.β, b ∈ E.tab.chars E.tab.exponent s.H ∧ b ≠ czero s.H :=
    fun b hb => nz_props (mem_msets _ _ _ hβ b hb)
  have hlen := ((mem_msets_iff _ _ (nz_sorted _ _ _) _).mp hβ).1
  have hHY : Hs ≤ Ys := by
    intro g hg
    rw [hLY.mem_iff]
    exact hYH _ ((hLH.mem_iff g).mp hg)
  have hYcent : Ys ≤ Subgroup.centralizer (Hs : Set G) := by
    intro y hy
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have h1 := hYc _ ((hLY.mem_iff y).mp hy)
    simp only [GTab.cent, List.mem_filter, List.all_eq_true, beq_iff_eq] at h1
    have h2 := h1.2 _ ((hLH.mem_iff h).mp hh)
    rw [idx_mul, idx_mul] at h2
    exact idx_inj E h2.symm
  refine ⟨⟨Hs, Ys, hHY, hYcent, ((s.β.map (tc E s.H) : List (G → Circle)) : Multiset (G → Circle)),
    ?_, ?_, ?_, ?_, ?_⟩, hLH, hLY, rfl⟩
  · intro b hb
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hb)
    exact toCircle_isChr_of_mem_chars hLH (hβmem χ hχ).1
  · intro b hb h1
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hb)
    exact (hβmem χ hχ).2 (toCircle_injective hLH hD (isHom_of_mem_chars _ _ _ (hβmem χ hχ).1)
      (isHom_czero E.tab hD _) (h1.trans (tc_czero E _).symm))
  · rw [Multiset.coe_card, List.length_map, hlen]; omega
  · rw [Multiset.coe_card, List.length_map, hlen]; omega
  · intro x hx hker
    exact (generates_iff hLH hab (fun b hb => isHom_of_mem_chars _ _ _ (hβmem b hb).1)).mp hg x hx
      (fun b hb => hker _ (Multiset.mem_coe.mpr (List.mem_map_of_mem hb)))

/-- Every abstract symbol corresponds to a model symbol. -/
theorem exists_model (t : Thm52.Sym G n) : ∃ s ∈ E.tab.symbols n, Rel E n s t := by
  obtain ⟨H, hH, hLH⟩ := subgroups_complete E t.H
  obtain ⟨Y, hY, hLY⟩ := subgroups_complete E t.Y
  have hD := exponent_pos E.tab
  have hab := isAbelian_of_comm hLH t.comm
  have hne : (H != [E.tab.one]) = true := by
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp t.card_pos
    obtain ⟨g, hg⟩ := Function.ne_iff.mp (t.ne_one b hb)
    have hgH : g ∈ t.H := by
      by_contra h
      exact hg (by rw [(t.isChr b hb).1 g h]; rfl)
    by_contra hcon
    have hH1 : H = [E.tab.one] := by simpa using hcon
    have h1 : idx E g ∈ H := (hLH.mem_iff g).mp hgH
    rw [hH1] at h1
    have h2 : idx E g = idx E 1 := by simpa [idx_one] using h1
    have hg1 : g = 1 := idx_inj E h2
    subst hg1
    exact hg (by rw [isChr_one (t.isChr b hb)]; rfl)
  have hYs : Y ∈ E.tab.ysOf H := by
    rw [mem_ysOf]
    refine ⟨hY, fun x hx => ?_, fun x hx => ?_⟩
    · have hxl := hLH.lt x hx
      have h1 : E.els[x] ∈ t.H := (hLH.mem_iff _).mpr (by rw [idx_els E x hxl]; exact hx)
      have := (hLY.mem_iff _).mp (t.hHY h1)
      rwa [idx_els E x hxl] at this
    · have hxl := hLY.lt x hx
      have hxY : E.els[x] ∈ t.Y := (hLY.mem_iff _).mpr (by rw [idx_els E x hxl]; exact hx)
      have hc := Subgroup.mem_centralizer_iff.mp (t.hY hxY)
      simp only [GTab.cent, List.mem_filter, List.all_eq_true, beq_iff_eq, GTab.elems, List.mem_range]
      refine ⟨hxl, fun h hh => ?_⟩
      have hhl := hLH.lt h hh
      have h1 := hc E.els[h] ((hLH.mem_iff _).mpr (by rw [idx_els E h hhl]; exact hh))
      have h2 := congrArg (idx E) h1
      rw [← idx_mul, ← idx_mul, idx_els E h hhl, idx_els E x hxl] at h2
      exact h2.symm
  obtain ⟨l, hl⟩ : ∃ l : List Chr, (l : Multiset Chr) = t.β.map (chrOf E H) := Quotient.exists_rep _
  have hspec : ∀ b ∈ t.β, chrOf E H b ∈ E.tab.chars E.tab.exponent H ∧ tc E H (chrOf E H b) = b :=
    fun b hb => chrOf_spec hLH (t.isChr b hb)
  have hperm : (sortBy lexLt l).Perm l := sortBy_perm _ l
  have hβl : ((sortBy lexLt l : List Chr) : Multiset Chr) = t.β.map (chrOf E H) := by
    rw [Multiset.coe_eq_coe.mpr hperm, hl]
  have hmemβl : ∀ χ ∈ sortBy lexLt l, ∃ b ∈ t.β, chrOf E H b = χ := fun χ hχ => by
    have : χ ∈ t.β.map (chrOf E H) := by rw [← hβl]; exact Multiset.mem_coe.mpr hχ
    exact Multiset.mem_map.mp this
  have hlen : (sortBy lexLt l).length = Multiset.card t.β := by
    have := congrArg Multiset.card hβl
    simpa using this
  have hmapβ : (((sortBy lexLt l).map (tc E H) : List (G → Circle)) : Multiset (G → Circle)) = t.β := by
    rw [← Multiset.map_coe, hβl, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' t.β]
    exact Multiset.map_congr rfl (fun b hb => (hspec b hb).2)
  have hcp := t.card_pos
  have hcn := t.card_le
  refine ⟨⟨H, Y, sortBy lexLt l⟩, ?_, hLH, hLY, hmapβ.symm⟩
  refine (mem_symbols_iff _ _ _).mpr ⟨hH, hne, hab, hYs, Multiset.card t.β - 1, by omega, ?_, ?_⟩
  · refine (mem_msets_iff _ _ (nz_sorted _ _ _) _).mpr ⟨by simp only []; omega, fun χ hχ => ?_, sortBy_sorted l⟩
    obtain ⟨b, hb, rfl⟩ := hmemβl χ hχ
    rw [List.mem_filter]
    refine ⟨(hspec b hb).1, ?_⟩
    simp only [bne_iff_ne, ne_eq]
    intro h
    apply t.ne_one b hb
    rw [← (hspec b hb).2, h]
    exact tc_czero E H
  · refine (generates_iff hLH hab (fun χ hχ => ?_)).mpr ?_
    · obtain ⟨b, hb, rfl⟩ := hmemβl χ hχ
      exact isHom_of_mem_chars _ _ _ (hspec b hb).1
    · intro x hx hker
      refine t.gen x hx fun b hb => ?_
      have hmem : chrOf E H b ∈ sortBy lexLt l := by
        have : chrOf E H b ∈ ((sortBy lexLt l : List Chr) : Multiset Chr) := by
          rw [hβl]; exact Multiset.mem_map_of_mem _ hb
        exact Multiset.mem_coe.mp this
      have := hker (chrOf E H b) hmem
      rwa [(hspec b hb).2] at this

theorem map_chrOf_tc {H : List ℕ} {Hs : Subgroup G} (hL : IsListOf E H Hs) (l : List Chr)
    (hl : ∀ χ ∈ l, χ ∈ E.tab.chars E.tab.exponent H) : (l.map (tc E H)).map (chrOf E H) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left (fun χ hχ => chrOf_tc hL (hl χ hχ))

/-- The correspondence is injective on model symbols. -/
theorem rel_inj {s s' : SNFCert.BC.Sym} {t : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n)
    (hs' : s' ∈ E.tab.symbols n) (h : Rel E n s t) (h' : Rel E n s' t) : s = s' := by
  obtain ⟨hH, -, -, hY, r, hr, hβ, -⟩ := (mem_symbols_iff _ _ _).mp hs
  obtain ⟨hH', -, -, hY', r', hr', hβ', -⟩ := (mem_symbols_iff _ _ _).mp hs'
  have hHeq : s.H = s'.H :=
    listOf_list_unique h.1 h'.1 (subgroups_sorted _ _ hH) (subgroups_sorted _ _ hH')
  have hYeq : s.Y = s'.Y :=
    listOf_list_unique h.2.1 h'.2.1 (subgroups_sorted _ _ ((mem_ysOf _ _ _).mp hY).1)
      (subgroups_sorted _ _ ((mem_ysOf _ _ _).mp hY').1)
  have h2 := h'.2.2
  rw [← hHeq] at h2
  have hperm : (s.β.map (tc E s.H)).Perm (s'.β.map (tc E s.H)) := Multiset.coe_eq_coe.mp (h.2.2.symm.trans h2)
  have hperm2 := hperm.map (chrOf E s.H)
  have hs1 : ∀ χ ∈ s.β, χ ∈ E.tab.chars E.tab.exponent s.H :=
    fun χ hχ => (nz_props (mem_msets _ _ _ hβ χ hχ)).1
  have hs2 : ∀ χ ∈ s'.β, χ ∈ E.tab.chars E.tab.exponent s.H := by
    rw [hHeq]; exact fun χ hχ => (nz_props (mem_msets _ _ _ hβ' χ hχ)).1
  rw [map_chrOf_tc h.1 _ hs1, map_chrOf_tc h.1 _ hs2] at hperm2
  have hβeq : s.β = s'.β := List.Perm.eq_of_pairwise (fun a b _ _ hab hba => LeC.antisymm hab hba)
    ((mem_msets_iff _ _ (nz_sorted _ _ _) _).mp hβ).2.2
    (by rw [← hHeq] at hβ'; exact ((mem_msets_iff _ _ (nz_sorted _ _ _) _).mp hβ').2.2) hperm2
  cases s; cases s'
  simp only at hHeq hYeq hβeq
  subst hHeq hYeq hβeq
  rfl

/-- The correspondence is a function on the abstract side. -/
theorem rel_fun {s : SNFCert.BC.Sym} {t t' : Thm52.Sym G n} (h : Rel E n s t) (h' : Rel E n s t') : t = t' :=
  Thm52.Sym.ext (listOf_subgroup_unique h.1 h'.1) (listOf_subgroup_unique h.2.1 h'.2.1) (h.2.2.trans h'.2.2.symm)

/-- **REVIEW — the dictionary.**  The abstract symbol (R7) corresponding to the `j`-th model symbol (choice of the
abstract symbol of `exists_rel`, unique by `rel_fun`). -/
noncomputable def symOfModel {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) : Thm52.Sym G n :=
  (exists_rel hs).choose

theorem symOfModel_rel {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) : Rel E n s (symOfModel hs) :=
  (exists_rel hs).choose_spec

/-- **Main theorem (B6a).**  For every enumerated finite group `E` and every `n`, the symbols of the model
`E.tab.symbols n` are in bijection with R7's abstract symbols `Thm52.Sym G n` via `symOfModel`. -/
noncomputable def symbolsEquiv (E : GroupEnum G) (n : ℕ) :
    {s // s ∈ E.tab.symbols n} ≃ Thm52.Sym G n :=
  Equiv.ofBijective (fun s => symOfModel s.2)
    ⟨fun s s' h => Subtype.ext (rel_inj s.2 s'.2 (symOfModel_rel s.2)
        (by have h' : symOfModel s.2 = symOfModel s'.2 := h
            rw [h']; exact symOfModel_rel s'.2)),
     fun t => by
      obtain ⟨s, hs, hr⟩ := exists_model (E := E) t
      exact ⟨⟨s, hs⟩, rel_fun (symOfModel_rel hs) hr⟩⟩

end Dict

/-! ## 5. The list of symbols has no repeated entry; cardinality -/

section Nodup

variable {G : Type} [Group G] [DecidableEq G]

theorem nodup_flatMap_key {α β κ : Type} (l : List α) (f : α → List β) (k : β → κ) (key : α → κ)
    (hl : l.Nodup) (hf : ∀ x ∈ l, (f x).Nodup) (hk : ∀ x ∈ l, ∀ y ∈ f x, k y = key x)
    (hinj : ∀ x ∈ l, ∀ x' ∈ l, key x = key x' → x = x') : (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, hl.imp_of_mem ?_⟩
  intro a b ha hb hab y hya hyb
  exact hab (hinj a ha b hb ((hk a ha y hya).symm.trans (hk b hb y hyb)))

theorem nodup_msets {α : Type} (r : ℕ) : ∀ L : List α, L.Nodup → (msets L r).Nodup := by
  induction r with
  | zero => intro L _; simp [msets_zero]
  | succ r ihr =>
    intro L
    induction L with
    | nil => intro _; simp [msets_nil_succ]
    | cons a L ihL =>
      intro hL
      rw [List.nodup_cons] at hL
      rw [msets_cons_succ, List.nodup_append]
      refine ⟨(ihr (a :: L) (List.nodup_cons.mpr hL)).map (List.cons_injective), ihL hL.2, ?_⟩
      intro x hx y hy hxy
      obtain ⟨β', -, rfl⟩ := List.mem_map.mp hx
      rw [← hxy] at hy
      exact hL.1 (mem_msets L (r + 1) _ hy a List.mem_cons_self)

/-- **`T.symbols n` has no repeated entry** (for the table of a group; uses B4's `subgroups_nodup`). -/
theorem symbols_nodup (E : GroupEnum G) (n : ℕ) : (E.tab.symbols n).Nodup := by
  have hsub := subgroups_nodup E.tab E.isGroupTab
  unfold GTab.symbols
  dsimp only
  refine nodup_flatMap_key _ _ (fun y : SNFCert.BC.Sym => y.H) id (hsub.filter _) ?_ ?_ ?_
  · intro H hH
    unfold GTab.symbolsOfH
    dsimp only
    refine nodup_flatMap_key _ _ (fun y : SNFCert.BC.Sym => y.β.length) (fun r => r + 1)
      List.nodup_range ?_ ?_ ?_
    · intro r hr
      have hnz : ((E.tab.chars E.tab.exponent H).filter fun c => c != czero H).Nodup :=
        ((nodup_of_pairwise_ltc (chars_sorted _ _ _)).filter _)
      refine nodup_flatMap_key _ _ (fun y : SNFCert.BC.Sym => y.β) id
        ((nodup_msets _ _ hnz).filter _) ?_ ?_ ?_
      · intro β _
        refine List.Nodup.map (fun a b h => ?_) (hsub.filter _)
        simpa using h
      · intro β _ y hy
        simp only [List.mem_map] at hy
        obtain ⟨Y, -, rfl⟩ := hy
        rfl
      · intro β _ β' _ h; exact h
    · intro r hr y hy
      simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at hy
      obtain ⟨β, ⟨hβ, -⟩, Y, -, rfl⟩ := hy
      exact ((mem_msets_iff _ _ (nz_sorted _ _ _) _).mp hβ).1
    · intro r _ r' _ h; omega
  · intro H _ y hy
    simp only [GTab.symbolsOfH, List.mem_flatMap, List.mem_filter, List.mem_map] at hy
    obtain ⟨r, -, β, -, Y, -, rfl⟩ := hy
    rfl
  · intro H _ H' _ h; exact h

/-- **Cardinality corollary.**  The number of symbols of the model is the number of abstract symbols. -/
theorem card_symbols (E : GroupEnum G) (n : ℕ) : (E.tab.symbols n).length = Nat.card (Thm52.Sym G n) := by
  classical
  rw [← Nat.card_congr (symbolsEquiv E n)]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun s => s ∈ (E.tab.symbols n).toFinset) (by simp)),
    Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup (symbols_nodup E n)]

end Nodup

end SNFCert.Roadmap.SymBridge

#print axioms SNFCert.Roadmap.SymBridge.symbolsEquiv
#print axioms SNFCert.Roadmap.SymBridge.symbols_nodup
#print axioms SNFCert.Roadmap.SymBridge.card_symbols
