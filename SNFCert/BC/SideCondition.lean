import SNFCert.BC.Char
import SNFCert.PresentedLattice

/-!
# The (B2) side condition, in general (task C9, T3)

The code of `relB2` decides "some `b_k ∈ ⟨δ⟩`" with `charSpan D H [δ]` (fuel `|H|`); the paper/spec say
"`β|_{ker δ}` has a zero entry".  C2 and C8 only *tested* the equivalence (S₃, …).  Here it is a theorem:

**`mem_charSpan_iff`**: for a duplicate-free list `H` closed under the table multiplication and
homomorphisms `b, δ : H → ℤ/D` (value lists, `ZHom`; `isHom` implies it),
`b ∈ charSpan D H [δ] ↔ ∀ x ∈ H, δ(x) = 0 → b(x) = 0`.

Ingredients, all proved here:
* `zmod_graph`      : in `ZMod D`, an additive subgroup of pairs whose first coordinate determines the second is
                      the graph of multiplication by some `m : ℕ` (uses that subgroups of `ZMod D` are cyclic and the
                      counting of `t`-torsion in a cyclic group);
* `go_spec`, `charSpan_sound`, `cnsmul_mem_charSpan` : `charSpan D H [δ]` consists of multiples of `δ`, and contains
                      all `j • δ` with `j ≤ |H|` (the fuel `|H|` suffices because `ord δ = |δ(H)| ≤ |H|`, see the proof
                      of `mem_charSpan_iff`);
* arithmetic of value lists mod `D` as functions to `ZMod D` (`zc`, `zc_cadd`, `zc_cnsmul`, `chr_ext`).
-/

namespace SNFCert.BC

theorem nsmul_succ_mem {A : Type*} [AddCommGroup A] (P : Set A)
    (hadd : ∀ p ∈ P, ∀ q ∈ P, p + q ∈ P) {p : A} (hp : p ∈ P) : ∀ k : ℕ, (k + 1) • p ∈ P := by
  intro k; induction k with
  | zero => simpa using hp
  | succ k ih => rw [succ_nsmul]; exact hadd _ ih _ hp

/-- A nonempty subset of a finite group closed under `+` is a subgroup. -/
def addSubgroupOfAddClosed {A : Type*} [AddCommGroup A] [Finite A] (P : Set A) (hne : P.Nonempty)
    (hadd : ∀ p ∈ P, ∀ q ∈ P, p + q ∈ P) : AddSubgroup A where
  carrier := P
  add_mem' := fun {a b} ha hb => hadd a ha b hb
  zero_mem' := by
    obtain ⟨p, hp⟩ := hne
    have := nsmul_succ_mem P hadd hp (addOrderOf p - 1)
    rwa [Nat.sub_add_cancel (addOrderOf_pos p), addOrderOf_nsmul_eq_zero] at this
  neg_mem' := by
    intro p hp
    have h0 : (0 : A) ∈ P := by
      have := nsmul_succ_mem P hadd hp (addOrderOf p - 1)
      rwa [Nat.sub_add_cancel (addOrderOf_pos p), addOrderOf_nsmul_eq_zero] at this
    have hs : (addOrderOf p - 1) • p + p = 0 := by
      rw [← succ_nsmul, Nat.sub_add_cancel (addOrderOf_pos p), addOrderOf_nsmul_eq_zero]
    have hneg : (addOrderOf p - 1) • p = -p := eq_neg_of_add_eq_zero_left hs
    rw [← hneg]
    rcases Nat.eq_zero_or_pos (addOrderOf p - 1) with h | h
    · rw [h]; simpa using h0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hk]; exact nsmul_succ_mem P hadd hp k


/-- Over `ZMod D`: an additive subgroup `Q` of pairs in which the first coordinate determines the
second (`p.1 = 0 → p.2 = 0`) is the graph of multiplication by some natural number `m`. -/
theorem zmod_graph (D : ℕ) [NeZero D] (Q : AddSubgroup (ZMod D × ZMod D))
    (hker : ∀ p ∈ Q, p.1 = 0 → p.2 = 0) : ∃ m : ℕ, ∀ p ∈ Q, p.2 = m • p.1 := by
  classical
  let I : AddSubgroup (ZMod D) := Q.map (AddMonoidHom.fst (ZMod D) (ZMod D))
  have : IsAddCyclic I := inferInstance
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := I)
  set γ : ZMod D := (g : ZMod D) with hγ
  have hγI : γ ∈ I := g.2
  obtain ⟨p0, hp0Q, hp0⟩ := AddSubgroup.mem_map.mp hγI
  have hp0' : p0.1 = γ := hp0
  set c : ZMod D := p0.2 with hc
  -- every element of `I` is a multiple of `γ`
  have hmult : ∀ y ∈ I, ∃ k : ℤ, k • γ = y := by
    intro y hy
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨y, hy⟩)
    refine ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    simpa using this
  -- c is a multiple of γ
  have hcm : ∃ k : ℤ, k • γ = c := by
    set t := addOrderOf γ with ht
    have htpos : 0 < t := addOrderOf_pos γ
    have htc : t • c = 0 := by
      have hmem : t • p0 ∈ Q := Q.nsmul_mem hp0Q t
      have h1 : (t • p0).1 = 0 := by
        rw [Prod.smul_fst, hp0', ht]; exact addOrderOf_nsmul_eq_zero γ
      have := hker _ hmem h1
      simpa using this
    let S : Finset (ZMod D) := Finset.univ.filter fun x => t • x = 0
    have hS : S.card ≤ t := IsAddCyclic.card_nsmul_eq_zero_le htpos
    let Z : Finset (ZMod D) := (AddSubgroup.zmultiples γ : Set (ZMod D)).toFinset
    have hZcard : Z.card = t := by
      simp only [Z, Set.toFinset_card]
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_zmultiples γ
    have hZS : Z ⊆ S := by
      intro x hx
      simp only [Z, Set.mem_toFinset, SetLike.mem_coe] at hx
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [smul_comm, ht, addOrderOf_nsmul_eq_zero, smul_zero]
    have hSZ : Z = S := Finset.eq_of_subset_of_card_le hZS (by rw [hZcard]; exact hS)
    have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc⟩
    rw [← hSZ] at hcS
    simp only [Z, Set.mem_toFinset, SetLike.mem_coe] at hcS
    exact AddSubgroup.mem_zmultiples_iff.mp hcS
  obtain ⟨k0, hk0⟩ := hcm
  -- m := the natural number representing k0 in ZMod D
  refine ⟨(k0 : ZMod D).val, ?_⟩
  intro p hp
  have hp1 : p.1 ∈ I := AddSubgroup.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨k, hk⟩ := hmult _ hp1
  have hmem : p - k • p0 ∈ Q := Q.sub_mem hp (Q.zsmul_mem hp0Q k)
  have h1 : (p - k • p0).1 = 0 := by rw [Prod.fst_sub, Prod.smul_fst, hp0', hk, sub_self]
  have h2 := hker _ hmem h1
  have h3 : p.2 = k • c := by
    simpa [hc, sub_eq_zero] using h2
  rw [h3, ← hk, ← hk0]
  have : ((k0 : ZMod D).val : ZMod D) = (k0 : ZMod D) := ZMod.natCast_zmod_val _
  simp only [nsmul_eq_mul, zsmul_eq_mul]
  rw [this]
  push_cast
  ring


/-! ## Value lists as functions to `ZMod D` -/

/-- `m • a`: pointwise multiple of a character (values mod `D`). -/
def cnsmul (D m : ℕ) (a : Chr) : Chr := a.map fun x => (m * x) % D

/-- Entry `p` of a value list, as an element of `ZMod D` (`0` past the end). -/
def zc (D : ℕ) (a : Chr) (p : ℕ) : ZMod D := ((a.getD p 0 : ℕ) : ZMod D)

theorem getD_zero_of_ge (a : List ℕ) {p : ℕ} (h : a.length ≤ p) : a.getD p 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem length_cnsmul (D m : ℕ) (a : Chr) : (cnsmul D m a).length = a.length := by simp [cnsmul]
theorem length_cadd (D : ℕ) (a b : Chr) : (cadd D a b).length = min a.length b.length := by
  simp [cadd]
theorem length_czero (H : List ℕ) : (czero H).length = H.length := by simp [czero]

theorem zc_cadd (D : ℕ) (a b : Chr) (L : ℕ) (ha : a.length = L) (hb : b.length = L) (p : ℕ) :
    zc D (cadd D a b) p = zc D a p + zc D b p := by
  by_cases hp : p < L
  · have hpa : p < a.length := ha ▸ hp
    have hpb : p < b.length := hb ▸ hp
    have hpz : p < (cadd D a b).length := by rw [length_cadd]; omega
    unfold zc
    rw [List.getD_eq_getElem _ _ hpa, List.getD_eq_getElem _ _ hpb, List.getD_eq_getElem _ _ hpz]
    simp only [cadd, List.getElem_zipWith]
    rw [ZMod.natCast_mod]; push_cast; rfl
  · have h1 : (cadd D a b).length ≤ p := by rw [length_cadd]; omega
    unfold zc
    rw [getD_zero_of_ge a (by omega), getD_zero_of_ge b (by omega), getD_zero_of_ge _ h1]; simp

theorem zc_cnsmul (D m : ℕ) (a : Chr) (p : ℕ) : zc D (cnsmul D m a) p = (m : ZMod D) * zc D a p := by
  by_cases hp : p < a.length
  · have hpz : p < (cnsmul D m a).length := by rw [length_cnsmul]; exact hp
    unfold zc
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hpz]
    simp only [cnsmul, List.getElem_map]
    rw [ZMod.natCast_mod]; push_cast; rfl
  · have h1 : (cnsmul D m a).length ≤ p := by rw [length_cnsmul]; omega
    unfold zc
    rw [getD_zero_of_ge a (by omega), getD_zero_of_ge _ h1]; simp

theorem zc_czero (D : ℕ) (H : List ℕ) (p : ℕ) : zc D (czero H) p = 0 := by
  by_cases hp : p < H.length
  · have : p < (czero H).length := by rw [length_czero]; exact hp
    unfold zc
    rw [List.getD_eq_getElem _ _ this]
    simp [czero]
  · have : (czero H).length ≤ p := by rw [length_czero]; omega
    unfold zc
    rw [getD_zero_of_ge _ this]; simp

theorem lt_cadd (D : ℕ) (hD : 0 < D) (a b : Chr) : ∀ x ∈ cadd D a b, x < D := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [cadd, List.getElem_zipWith]
  exact Nat.mod_lt _ hD

theorem lt_cnsmul (D : ℕ) (hD : 0 < D) (m : ℕ) (a : Chr) : ∀ x ∈ cnsmul D m a, x < D := by
  intro x hx
  simp only [cnsmul, List.mem_map] at hx
  obtain ⟨u, -, rfl⟩ := hx
  exact Nat.mod_lt _ hD

theorem lt_czero (D : ℕ) (hD : 0 < D) (H : List ℕ) : ∀ x ∈ czero H, x < D := by
  intro x hx
  simp only [czero, List.mem_map] at hx
  obtain ⟨u, -, rfl⟩ := hx
  exact hD

/-- Two value lists of the same length with entries `< D` and the same `ZMod D` entries are equal. -/
theorem chr_ext (D : ℕ) [NeZero D] (a b : Chr) (hl : a.length = b.length) (ha : ∀ x ∈ a, x < D)
    (hb : ∀ x ∈ b, x < D) (h : ∀ p, zc D a p = zc D b p) : a = b := by
  apply List.ext_getElem hl
  intro p hpa hpb
  have h1 := h p
  simp only [zc, List.getD_eq_getElem _ _ hpa, List.getD_eq_getElem _ _ hpb] at h1
  have e := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (ha _ (List.getElem_mem hpa)),
    Nat.mod_eq_of_lt (hb _ (List.getElem_mem hpb))] at e
  exact e


/-! ## `charSpan` of one character -/

theorem nodup_foldl_dedup {α : Type} [BEq α] [LawfulBEq α] (l acc : List α) (h : acc.Nodup) :
    (l.foldl (fun acc r => if acc.contains r then acc else acc ++ [r]) acc).Nodup := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons r t ih =>
    simp only [List.foldl_cons]
    by_cases hc : acc.contains r = true
    · rw [show (if acc.contains r = true then acc else acc ++ [r]) = acc by simp [List.contains_iff_mem.mp hc]]
      exact ih acc h
    · have hn : r ∉ acc := fun hm => hc (List.contains_iff_mem.mpr hm)
      rw [show (if acc.contains r = true then acc else acc ++ [r]) = acc ++ [r] by simp [hn]]
      apply ih
      rw [List.nodup_append]
      refine ⟨h, List.nodup_singleton r, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact fun e => hn (e ▸ ha)

theorem nodup_uniq {α : Type} [BEq α] [LawfulBEq α] (l : List α) : (uniq l).Nodup :=
  nodup_foldl_dedup l [] List.nodup_nil

theorem mem_uniq {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) : x ∈ uniq l ↔ x ∈ l := by
  unfold uniq; rw [mem_foldl_dedup]; simp

theorem cadd_cnsmul (D : ℕ) [NeZero D] (δ : Chr) (hδ : ∀ x ∈ δ, x < D) (j : ℕ) :
    cadd D (cnsmul D j δ) δ = cnsmul D (j + 1) δ := by
  apply chr_ext D
  · rw [length_cadd, length_cnsmul, length_cnsmul]; simp
  · exact lt_cadd D (Nat.pos_of_ne_zero (NeZero.ne D)) _ _
  · exact lt_cnsmul D (Nat.pos_of_ne_zero (NeZero.ne D)) _ _
  · intro p
    rw [zc_cadd D _ _ δ.length (by rw [length_cnsmul]) rfl, zc_cnsmul, zc_cnsmul]
    push_cast; ring

/-- Semantics of the `charSpan` iteration for one generator `δ`: the members are multiples of `δ`,
and all multiples `j • δ` with `j ≤ k + f` are found after `f` rounds started from `{0,…,k}•δ`. -/
theorem go_spec (D : ℕ) [NeZero D] (δ : Chr) (hδ : ∀ x ∈ δ, x < D) :
    ∀ (f : ℕ) (S : List Chr) (k : ℕ), S.Nodup → (∀ x, x ∈ S ↔ ∃ j ≤ k, x = cnsmul D j δ) →
      (∀ x ∈ charSpan.go D [δ] f S, ∃ j, x = cnsmul D j δ) ∧
      (∀ j ≤ k + f, cnsmul D j δ ∈ charSpan.go D [δ] f S) := by
  intro f
  induction f with
  | zero =>
    intro S k hnd hS
    simp only [charSpan.go]
    exact ⟨fun x hx => by obtain ⟨j, -, hj⟩ := (hS x).mp hx; exact ⟨j, hj⟩,
      fun j hj => (hS _).mpr ⟨j, by omega, rfl⟩⟩
  | succ f ih =>
    intro S k hnd hS
    set S' := uniq (S ++ S.flatMap fun s => [δ].map fun g => cadd D s g) with hS'
    have hmem' : ∀ x, x ∈ S' ↔ ∃ j ≤ k + 1, x = cnsmul D j δ := by
      intro x
      rw [hS', mem_uniq]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton, hS]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨s, ⟨j, hj, rfl⟩, g, hg, rfl⟩)
        · exact ⟨j, by omega, rfl⟩
        · rw [hg]; exact ⟨j + 1, by omega, (cadd_cnsmul D δ hδ j)⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases hjk : j ≤ k
        · exact Or.inl ⟨j, hjk, rfl⟩
        · refine Or.inr ⟨cnsmul D (j - 1) δ, ⟨j - 1, by omega, rfl⟩, δ, rfl, ?_⟩
          rw [cadd_cnsmul D δ hδ]; congr 2; omega
    have hnd' : S'.Nodup := nodup_uniq _
    simp only [charSpan.go]
    by_cases hlen : (S'.length == S.length) = true
    · -- stabilised: S' ⊆ S
      rw [if_pos hlen]
      have hlen' : S'.length = S.length := by simpa using hlen
      have hSS' : ∀ x ∈ S, x ∈ S' := by
        intro x hx
        obtain ⟨j, hj, hjx⟩ := (hS x).mp hx
        exact (hmem' x).mpr ⟨j, by omega, hjx⟩
      have hS'S : ∀ x ∈ S', x ∈ S := by
        intro x hx
        classical
        have hsub : S.toFinset ⊆ S'.toFinset := by
          intro y hy; simpa using hSS' y (by simpa using hy)
        have hc : S'.toFinset.card ≤ S.toFinset.card := by
          rw [List.toFinset_card_of_nodup hnd', List.toFinset_card_of_nodup hnd, hlen']
        have := Finset.eq_of_subset_of_card_le hsub hc
        have hx' : x ∈ S'.toFinset := by simpa using hx
        rw [← this] at hx'
        simpa using hx'
      have hshift : ∀ x ∈ S, cadd D x δ ∈ S := by
        intro x hx
        apply hS'S
        rw [hS', mem_uniq]
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton]
        exact Or.inr ⟨x, hx, δ, rfl, rfl⟩
      have hall : ∀ i, cnsmul D (k + i) δ ∈ S := by
        intro i
        induction i with
        | zero => exact (hS _).mpr ⟨k, le_refl _, rfl⟩
        | succ i ihi =>
          have := hshift _ ihi
          rw [cadd_cnsmul D δ hδ] at this
          simpa [← add_assoc] using this
      refine ⟨fun x hx => by obtain ⟨j, -, hj⟩ := (hS x).mp hx; exact ⟨j, hj⟩, ?_⟩
      intro j hj
      by_cases hjk : j ≤ k
      · exact (hS _).mpr ⟨j, hjk, rfl⟩
      · have := hall (j - k)
        rwa [show k + (j - k) = j by omega] at this
    · rw [if_neg hlen]
      obtain ⟨h1, h2⟩ := ih S' (k + 1) hnd' hmem'
      exact ⟨h1, fun j hj => h2 j (by omega)⟩


theorem czero_eq_cnsmul (D : ℕ) [NeZero D] (H : List ℕ) (δ : Chr) (hδL : δ.length = H.length) :
    czero H = cnsmul D 0 δ := by
  apply chr_ext D
  · rw [length_czero, length_cnsmul, hδL]
  · exact lt_czero D (Nat.pos_of_ne_zero (NeZero.ne D)) H
  · exact lt_cnsmul D (Nat.pos_of_ne_zero (NeZero.ne D)) 0 δ
  · intro p; rw [zc_czero, zc_cnsmul]; simp

/-- Members of `⟨δ⟩` are multiples of `δ`. -/
theorem charSpan_sound (D : ℕ) [NeZero D] (H : List ℕ) (δ : Chr) (hδ : ∀ x ∈ δ, x < D)
    (hδL : δ.length = H.length) {b : Chr} (hb : b ∈ charSpan D H [δ]) :
    ∃ j, b = cnsmul D j δ := by
  have := (go_spec D δ hδ H.length [czero H] 0 (List.nodup_singleton _) (by
    intro x
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, le_refl _, czero_eq_cnsmul D H δ hδL⟩
    · rintro ⟨j, hj, rfl⟩
      have : j = 0 := by omega
      subst this; exact (czero_eq_cnsmul D H δ hδL).symm)).1
  exact this b hb

/-- The multiples `j • δ`, `j ≤ |H|`, are in `⟨δ⟩` (the `|H|` rounds of `charSpan` suffice). -/
theorem cnsmul_mem_charSpan (D : ℕ) [NeZero D] (H : List ℕ) (δ : Chr) (hδ : ∀ x ∈ δ, x < D)
    (hδL : δ.length = H.length) {j : ℕ} (hj : j ≤ H.length) :
    cnsmul D j δ ∈ charSpan D H [δ] := by
  have := (go_spec D δ hδ H.length [czero H] 0 (List.nodup_singleton _) (by
    intro x
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, le_refl _, czero_eq_cnsmul D H δ hδL⟩
    · rintro ⟨j, hj, rfl⟩
      have : j = 0 := by omega
      subst this; exact (czero_eq_cnsmul D H δ hδL).symm)).2
  exact this j (by omega)

/-! ## Homomorphisms in the model -/

theorem isHom_spec {T : GTab} {D : ℕ} {H : List ℕ} {χ : Chr} (h : T.isHom D H χ = true) :
    χ.length = H.length ∧ (∀ x ∈ χ, x < D) ∧
      ∀ a ∈ H, ∀ c ∈ H, Chr.val H χ (T.mul a c) = (Chr.val H χ a + Chr.val H χ c) % D := by
  simp only [GTab.isHom, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hlt⟩, hadd⟩ := h
  exact ⟨hl, hlt, fun a ha c hc => by simpa using hadd a ha c hc⟩

theorem val_lt {D : ℕ} (hD : 0 < D) {H : List ℕ} {χ : Chr} (hlt : ∀ x ∈ χ, x < D) (x : ℕ) :
    Chr.val H χ x < D := by
  unfold Chr.val
  by_cases h : posOf x H < χ.length
  · rw [List.getD_eq_getElem _ _ h]; exact hlt _ (List.getElem_mem h)
  · rw [getD_zero_of_ge _ (by omega)]; exact hD

theorem zc_pos {D : ℕ} {H : List ℕ} (χ : Chr) (x : ℕ) :
    zc D χ (posOf x H) = ((Chr.val H χ x : ℕ) : ZMod D) := rfl

theorem zc_hom (T : GTab) (D : ℕ) [NeZero D] (H : List ℕ) {χ : Chr} (h : T.isHom D H χ = true)
    {a c : ℕ} (ha : a ∈ H) (hc : c ∈ H) :
    zc D χ (posOf (T.mul a c) H) = zc D χ (posOf a H) + zc D χ (posOf c H) := by
  obtain ⟨-, -, hadd⟩ := isHom_spec h
  rw [zc_pos, zc_pos, zc_pos, hadd a ha c hc, ZMod.natCast_mod]; push_cast; rfl


/-- `χ` is a homomorphism `H → ℤ/D`, stated for the `ZMod D` entries (weaker than `isHom`, and closed
under differences): right length, entries `< D`, and additive on the elements of `H`. -/
def ZHom (T : GTab) (D : ℕ) (H : List ℕ) (χ : Chr) : Prop :=
  χ.length = H.length ∧ (∀ x ∈ χ, x < D) ∧
    ∀ a ∈ H, ∀ c ∈ H, zc D χ (posOf (T.mul a c) H) = zc D χ (posOf a H) + zc D χ (posOf c H)

theorem ZHom.of_isHom (T : GTab) (D : ℕ) [NeZero D] (H : List ℕ) {χ : Chr}
    (h : T.isHom D H χ = true) : ZHom T D H χ := by
  obtain ⟨hl, hlt, -⟩ := isHom_spec h
  exact ⟨hl, hlt, fun a ha c hc => zc_hom T D H h ha hc⟩

theorem length_cneg (D : ℕ) (a : Chr) : (cneg D a).length = a.length := by simp [cneg]

theorem zc_cneg (D : ℕ) [NeZero D] (a : Chr) (p : ℕ) : zc D (cneg D a) p = - zc D a p := by
  by_cases hp : p < a.length
  · have hpz : p < (cneg D a).length := by rw [length_cneg]; exact hp
    unfold zc
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hpz]
    simp only [cneg, List.getElem_map]
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne D))).le,
      ZMod.natCast_self, ZMod.natCast_mod]
    ring
  · have h1 : (cneg D a).length ≤ p := by rw [length_cneg]; omega
    unfold zc
    rw [getD_zero_of_ge a (by omega), getD_zero_of_ge _ h1]; simp

theorem lt_cneg (D : ℕ) (hD : 0 < D) (a : Chr) : ∀ x ∈ cneg D a, x < D := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [cneg, List.getElem_map]
  exact Nat.mod_lt _ hD

theorem zc_csub (D : ℕ) [NeZero D] (a b : Chr) (L : ℕ) (ha : a.length = L) (hb : b.length = L)
    (p : ℕ) : zc D (csub D a b) p = zc D a p - zc D b p := by
  unfold csub
  rw [zc_cadd D a (cneg D b) L ha (by rw [length_cneg, hb]), zc_cneg]
  ring

/-- Differences of homomorphisms are homomorphisms. -/
theorem zhom_csub (T : GTab) (D : ℕ) [NeZero D] (H : List ℕ) {b₁ b₂ : Chr}
    (h₁ : ZHom T D H b₁) (h₂ : ZHom T D H b₂) : ZHom T D H (csub D b₁ b₂) := by
  obtain ⟨l₁, -, hom₁⟩ := h₁
  obtain ⟨l₂, -, hom₂⟩ := h₂
  refine ⟨?_, ?_, ?_⟩
  · unfold csub; rw [length_cadd, length_cneg, l₁, l₂]; simp
  · exact lt_cadd D (Nat.pos_of_ne_zero (NeZero.ne D)) _ _
  · intro a ha c hc
    rw [zc_csub D _ _ H.length l₁ l₂, zc_csub D _ _ H.length l₁ l₂, zc_csub D _ _ H.length l₁ l₂,
      hom₁ a ha c hc, hom₂ a ha c hc]
    ring

theorem natCast_eq_zero_of_lt {D u : ℕ} (hu : u < D) (h : ((u : ℕ) : ZMod D) = 0) : u = 0 :=
  Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff u D).mp h) hu

/-- **The (B2) side condition, for one character.**  Let `H` be a duplicate-free list closed under the
multiplication of the table, and `b`, `δ` homomorphisms `H → ℤ/D` (value lists).  Then
`b ∈ ⟨δ⟩` (`charSpan D H [δ]`, the code) iff `b` vanishes on `ker δ`. -/
theorem mem_charSpan_iff (T : GTab) (D : ℕ) [NeZero D] (H : List ℕ) (hnd : H.Nodup)
    (hHc : ∀ x ∈ H, ∀ y ∈ H, T.mul x y ∈ H) {b δ : Chr}
    (hb : ZHom T D H b) (hδ : ZHom T D H δ) :
    b ∈ charSpan D H [δ] ↔ ∀ x ∈ H, Chr.val H δ x = 0 → Chr.val H b x = 0 := by
  obtain ⟨hbL, hblt, hbh⟩ := hb
  obtain ⟨hδL, hδlt, hδh⟩ := hδ
  have hDpos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  constructor
  · intro hmem x hx hx0
    obtain ⟨j, rfl⟩ := charSpan_sound D H δ hδlt hδL hmem
    have h1 := zc_cnsmul D j δ (posOf x H)
    rw [zc_pos, zc_pos, hx0] at h1
    simp only [Nat.cast_zero, mul_zero] at h1
    exact natCast_eq_zero_of_lt (val_lt hDpos (lt_cnsmul D hDpos j δ) x) h1
  · intro hvan
    by_cases hH : H = []
    · subst hH
      have : b = [] := List.length_eq_zero_iff.mp (by simpa using hbL)
      subst this
      simp [charSpan, charSpan.go, czero]
    · classical
      let P : Set (ZMod D × ZMod D) := {p | ∃ x ∈ H, p = (zc D δ (posOf x H), zc D b (posOf x H))}
      have hne : P.Nonempty := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil H hH
        exact ⟨_, x, hx, rfl⟩
      have hadd : ∀ p ∈ P, ∀ q ∈ P, p + q ∈ P := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact ⟨T.mul x y, hHc x hx y hy, by
          simp [hδh x hx y hy, hbh x hx y hy]⟩
      let Q := addSubgroupOfAddClosed P hne hadd
      have hker : ∀ p ∈ Q, p.1 = 0 → p.2 = 0 := by
        rintro _ ⟨x, hx, rfl⟩ h1
        simp only [zc_pos] at h1 ⊢
        have h0 := natCast_eq_zero_of_lt (val_lt hDpos hδlt x) h1
        simp [hvan x hx h0]
      obtain ⟨m, hm⟩ := zmod_graph D Q hker
      -- the period of `δ` is at most `|H|`
      let I : AddSubgroup (ZMod D) := Q.map (AddMonoidHom.fst (ZMod D) (ZMod D))
      let t := Nat.card I
      have htpos : 0 < t := Nat.card_pos
      have htL : t ≤ H.length := by
        let F : Finset (ZMod D) := (H.map fun x => zc D δ (posOf x H)).toFinset
        have hsub : (I : Set (ZMod D)) ⊆ (F : Set (ZMod D)) := by
          intro y hy
          obtain ⟨p, ⟨x, hx, rfl⟩, rfl⟩ := AddSubgroup.mem_map.mp hy
          simp only [F, Finset.mem_coe, List.mem_toFinset, List.mem_map]
          exact ⟨x, hx, rfl⟩
        have h1 : t ≤ F.card := by
          have := Set.ncard_le_ncard hsub F.finite_toSet
          rwa [Set.ncard_coe_finset] at this
        exact h1.trans (List.toFinset_card_le _ |>.trans (by simp))
      have hmod : ∀ y ∈ I, (m % t) • y = m • y := by
        intro y hy
        have hdvd : addOrderOf y ∣ t := AddSubgroup.addOrderOf_dvd_natCard I hy
        have h0 : t • y = 0 := (addOrderOf_dvd_iff_nsmul_eq_zero).mp hdvd
        have h3 : (t * (m / t)) • y = 0 := by
          rw [mul_nsmul, h0]; simp
        calc (m % t) • y = (m % t) • y + (t * (m / t)) • y := by rw [h3, add_zero]
          _ = (m % t + t * (m / t)) • y := (add_nsmul _ _ _).symm
          _ = m • y := by rw [Nat.mod_add_div]
      -- hence `b = (m % t) • δ`
      have hbeq : b = cnsmul D (m % t) δ := by
        apply chr_ext D
        · rw [length_cnsmul, hbL, hδL]
        · exact hblt
        · exact lt_cnsmul D hDpos _ δ
        · intro p
          rw [zc_cnsmul]
          by_cases hp : p < H.length
          · have hpos : posOf (H[p]) H = p := hnd.idxOf_getElem p hp
            have hmem : (zc D δ p, zc D b p) ∈ Q := ⟨H[p], List.getElem_mem hp, by rw [hpos]⟩
            have h2 := hm _ hmem
            have hI : zc D δ p ∈ I := AddSubgroup.mem_map.mpr ⟨_, hmem, rfl⟩
            simp only at h2
            rw [h2, ← hmod _ hI, nsmul_eq_mul]
          · unfold zc
            rw [getD_zero_of_ge b (by omega), getD_zero_of_ge δ (by omega)]; simp
      rw [hbeq]
      exact cnsmul_mem_charSpan D H δ hδlt hδL ((Nat.mod_lt m htpos).le.trans htL)

end SNFCert.BC
