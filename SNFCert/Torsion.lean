import SNFCert.Core

/-!
# Theorem 2: splitting `Π_j ℤ/|d_j|` into a free part and a torsion part

Index bookkeeping only (no new mathematics): drop the `ℤ/1` factors, split off the zeros
(`ZMod 0 = ℤ`), and reindex the remaining factors by `Fin (torsionInvariants d).length`.
-/

open Matrix

namespace SNFCert

variable {n : ℕ}

/-! ## Generic additive equivalences of dependent products -/

/-- Reindexing a product along `e : ι ≃ κ`; additive because evaluation is pointwise. -/
def addPiCongrLeft' {ι κ : Type*} (P : ι → Type*) [∀ i, AddCommGroup (P i)] (e : ι ≃ κ) :
    (Π a, P a) ≃+ Π b, P (e.symm b) :=
  { Equiv.piCongrLeft' P e with map_add' := fun _ _ => rfl }

/-- Splitting a product according to a predicate on the index. -/
def addPiSubtypeProd {ι : Type*} (P : ι → Type*) [∀ i, AddCommGroup (P i)]
    (p : ι → Prop) [DecidablePred p] :
    (Π a, P a) ≃+ (Π a : {a // p a}, P a) × Π a : {a // ¬ p a}, P a :=
  { Equiv.piEquivPiSubtypeProd p P with map_add' := fun _ _ => rfl }

/-- Dropping the factors that are subsingletons. -/
def addPiDropTrivial {ι : Type*} (P : ι → Type*) [∀ i, AddCommGroup (P i)]
    (p : ι → Prop) [DecidablePred p] (h : ∀ i, ¬ p i → Subsingleton (P i)) :
    (Π a, P a) ≃+ Π a : {a // p a}, P a where
  toFun f a := f a
  invFun g a := if ha : p a then g ⟨a, ha⟩ else 0
  left_inv f := by
    funext a
    by_cases ha : p a
    · simp [ha]
    · have := h a ha
      exact Subsingleton.elim _ _
  right_inv g := by
    funext ⟨a, ha⟩
    simp [ha]
  map_add' _ _ := rfl

/-- `ZMod 0` is `ℤ`; stated for a propositional `k = 0`. -/
def zmodZeroEquiv {k : ℕ} (h : k = 0) : ZMod k ≃+ ℤ := by
  subst h
  exact AddEquiv.refl ℤ

/-! ## Indexing the filtered `finRange` -/

/-- `Fin (filter P (finRange n)).length ≃ {j // P j}`, given by `List.get`. -/
noncomputable def filterEquiv (P : Fin n → Prop) [DecidablePred P] :
    Fin ((List.finRange n).filter (fun j => decide (P j))).length ≃ {j // P j} :=
  Equiv.ofBijective
    (fun i => ⟨((List.finRange n).filter (fun j => decide (P j))).get i, by
      have := List.get_mem ((List.finRange n).filter (fun j => decide (P j))) i
      simpa using (List.mem_filter.mp this).2⟩)
    (by
      constructor
      · intro i i' h
        have hnd : ((List.finRange n).filter (fun j => decide (P j))).Nodup :=
          (List.nodup_finRange n).filter _
        exact (List.nodup_iff_injective_get.mp hnd) (congrArg Subtype.val h)
      · rintro ⟨j, hj⟩
        have : j ∈ (List.finRange n).filter (fun j => decide (P j)) := by simp [hj]
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp this
        exact ⟨i, Subtype.ext hi⟩)

theorem filterEquiv_val (P : Fin n → Prop) [DecidablePred P] (i) :
    ((filterEquiv P i).1) = ((List.finRange n).filter (fun j => decide (P j))).get i := rfl


/-! ## Assembling Theorem 2 -/

section Assemble

variable (d : Fin n → ℤ)

/-- The factors `ℤ/|d_j|`. -/
abbrev Fac (j : Fin n) : Type := ZMod (d j).natAbs

/-- Zero entries give the free part `ℤ^freeRank`. -/
noncomputable def freePart : (Π z : {j // d j = 0}, Fac d z) ≃+ (Fin (freeRank d) → ℤ) :=
  (AddEquiv.piCongrRight fun z => zmodZeroEquiv (by simp [z.2])).trans
    (addPiCongrLeft' (fun _ => ℤ) (filterEquiv (fun j => d j = 0)).symm)

/-- The nonzero entries with `|d_j| = 1` contribute `ℤ/1 = 0` and are dropped; what remains is
indexed by `{j // 1 < |d_j|}`. -/
noncomputable def torsionPartIdx :
    (Π x : {j // ¬ d j = 0}, Fac d x) ≃+ Π t : {j // 1 < (d j).natAbs}, Fac d t :=
  let Q : {j // ¬ d j = 0} → Prop := fun x => 1 < (d x.1).natAbs
  let ι : {x : {j // ¬ d j = 0} // Q x} ≃ {j // 1 < (d j).natAbs} :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun t => ⟨⟨t.1, fun h => by have := t.2; simp [h] at this⟩, t.2⟩
      left_inv := fun x => rfl
      right_inv := fun t => rfl }
  (addPiDropTrivial (fun x : {j // ¬ d j = 0} => Fac d x.1) Q (by
    intro x hx
    have h0 : (d x.1).natAbs ≠ 0 := by simpa using x.2
    have h1 : (d x.1).natAbs = 1 := by simp only [Q] at hx; omega
    show Subsingleton (ZMod (d x.1).natAbs)
    rw [h1]; infer_instance)).trans
    (addPiCongrLeft' (fun x : {x : {j // ¬ d j = 0} // Q x} => Fac d x.1.1) ι)

theorem torsionInvariants_length :
    (torsionInvariants d).length =
      ((List.finRange n).filter (fun j => decide (1 < (d j).natAbs))).length := by
  simp [torsionInvariants]

theorem get_map_eq {α β : Type*} (l : List α) (g : α → β) (k : Fin (l.map g).length) :
    (l.map g).get k = g (l.get ⟨k.1, by simpa using k.2⟩) := by
  simp [List.get_eq_getElem]

theorem torsionInvariants_get (k : Fin (torsionInvariants d).length) :
    (torsionInvariants d).get k =
      (d (((List.finRange n).filter (fun j => decide (1 < (d j).natAbs))).get
        ⟨k.1, by rw [← torsionInvariants_length]; exact k.2⟩)).natAbs := by
  exact get_map_eq _ _ k

/-- Reindex the torsion factors by `Fin (torsionInvariants d).length` and read off the orders. -/
noncomputable def torsionPartFin :
    (Π t : {j // 1 < (d j).natAbs}, Fac d t) ≃+
      Π i : Fin (torsionInvariants d).length, ZMod ((torsionInvariants d).get i) :=
  let τ := filterEquiv (fun j => 1 < (d j).natAbs)
  let c : Fin ((List.finRange n).filter (fun j => decide (1 < (d j).natAbs))).length ≃
      Fin (torsionInvariants d).length := finCongr (torsionInvariants_length d).symm
  ((addPiCongrLeft' (fun t : {j // 1 < (d j).natAbs} => Fac d t) τ.symm).trans
    (addPiCongrLeft' (fun i => Fac d (τ i)) c)).trans
    (AddEquiv.piCongrRight fun k => (ZMod.ringEquivCongr (torsionInvariants_get d k).symm).toAddEquiv)

/-- `Π_j ℤ/|d_j| ≃ ℤ^freeRank × Π_{|d_j|>1} ℤ/|d_j|`. -/
noncomputable def piZModEquivFreeTorsion :
    (Π j, ZMod (d j).natAbs) ≃+
      (Fin (freeRank d) → ℤ) ×
        Π i : Fin (torsionInvariants d).length, ZMod ((torsionInvariants d).get i) :=
  (addPiSubtypeProd (Fac d) (fun j => d j = 0)).trans
    ((freePart d).prodCongr ((torsionPartIdx d).trans (torsionPartFin d)))

end Assemble

/-- **Theorem 2.** Same hypotheses as Theorem 1:
`ℤⁿ / rowspan A ≃ ℤ^(#zeros) × Π_{|dᵢ|>1} ℤ/|dᵢ|`. -/
noncomputable def cokerEquivFreeTorsion {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (U : Matrix (Fin m) (Fin m) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin m) (Fin n) ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hUAV : U * A * V = D) (hD : IsDiagRect D) :
    Coker A ≃+ (Fin (freeRank (diagEntry D)) → ℤ) ×
      Π i : Fin (torsionInvariants (diagEntry D)).length,
        ZMod ((torsionInvariants (diagEntry D)).get i) :=
  (cokerEquivPiZMod A U V D hU hV hUAV hD).trans (piZModEquivFreeTorsion (diagEntry D))

theorem coker_equiv_free_prod_torsion {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (U : Matrix (Fin m) (Fin m) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin m) (Fin n) ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hUAV : U * A * V = D) (hD : IsDiagRect D) :
    Nonempty (Coker A ≃+ (Fin (freeRank (diagEntry D)) → ℤ) ×
      Π i : Fin (torsionInvariants (diagEntry D)).length,
        ZMod ((torsionInvariants (diagEntry D)).get i)) :=
  ⟨cokerEquivFreeTorsion A U V D hU hV hUAV hD⟩

end SNFCert
