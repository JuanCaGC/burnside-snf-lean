import SNFCert.BC.Model

/-!
# Staging lemmas for the kernel evaluation of the model (task C7)

The model `GTab.relationRows` is an ordinary computation; for `S₄` one kernel evaluation of all of it runs
out of memory.  The way out used in `SNFCert/BC/Stage/*.lean` is to prove, for each *stage*, a theorem

    `computation(literal inputs) = literal output`        (`by decide +kernel`)

and to chain these theorems with the lemmas below.  **Nothing in this file changes a definition of the model**:
every `*_eq` lemma is `rfl` (it only re-expresses a model definition with an intermediate result as an
explicit argument), and the `*_stage` lemmas are the little proofs that glue the stages together.  The literals
are produced by an untrusted script (`SNFCert/BC/StageGen.lean`); only the theorems `computation = literal`
are trusted.
-/

namespace SNFCert.BC

open SNFCert

-- Propositional equality of symbols is decidable (the model itself only uses the derived `BEq`; this instance is
-- needed to state `computation = literal` for lists of symbols).
deriving instance DecidableEq for Sym

namespace GTab

/-! ## Equality of tables -/

theorem ext' {a b : GTab} (h1 : a.size = b.size) (h2 : a.tab = b.tab) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

/-! ## Subgroups: three `joinStep` stages -/

/-- The fixpoint iteration `subgroups.go` after one step that changed the length. -/
theorem go_step (T : GTab) (reps : List ℕ) (f : ℕ) (S S' : List GSub)
    (h : T.joinStep reps S = S') (hne : (S'.length == S.length) = false) :
    GTab.subgroups.go T reps (f + 1) S = GTab.subgroups.go T reps f S' := by
  rw [GTab.subgroups.go.eq_2, h, hne]; rfl

/-- The fixpoint iteration `subgroups.go` after a step that did not change the length. -/
theorem go_fix (T : GTab) (reps : List ℕ) (f : ℕ) (S : List GSub)
    (h : ((T.joinStep reps S).length == S.length) = true) :
    GTab.subgroups.go T reps (f + 1) S = S := by
  rw [GTab.subgroups.go.eq_2]; simp [h]

/-- `subgroups` from three staged `joinStep`s: `S0 = [([], [1])] → S1 → S2` and `joinStep S2` has the same
length as `S2`.  `f + 3` is the number of rounds the definition allows (`T.size`). -/
theorem subgroups_stage {T : GTab} {reps : List ℕ} {S1 S2 : List GSub} {f : ℕ}
    (hsize : T.size = f + 3) (hr : T.cyclicReps = reps)
    (h1 : T.joinStep reps [([], [T.one])] = S1) (h2 : T.joinStep reps S1 = S2)
    (h3 : ((T.joinStep reps S2).length == S2.length) = true)
    (n1 : (S1.length == 1) = false) (n2 : (S2.length == S1.length) = false) :
    T.subgroups = S2.map Prod.snd := by
  have e : T.subgroups = (GTab.subgroups.go T reps T.size [([], [T.one])]).map Prod.snd := by
    unfold GTab.subgroups; rw [hr]
  rw [e, hsize, go_step T reps (f + 2) _ S1 h1 n1, go_step T reps (f + 1) _ S2 h2 n2, go_fix T reps f _ h3]

/-! ## Symbols -/

/-- `ysOf` with the list of all subgroups given as an argument. -/
def ysOfW (T : GTab) (subs : List (List ℕ)) (H : List ℕ) : List (List ℕ) :=
  let Z := T.cent H
  subs.filter fun K => subsetB H K && subsetB K Z

theorem ysOf_eq (T : GTab) (H : List ℕ) : T.ysOf H = T.ysOfW T.subgroups H := rfl

theorem ysOf_stage {T : GTab} {subs ys : List (List ℕ)} {H : List ℕ} (hs : T.subgroups = subs)
    (h : T.ysOfW subs H = ys) : T.ysOf H = ys := by rw [ysOf_eq, hs, h]

/-- `symbolsOfH` with the characters and the `Y`s given as arguments. -/
def symbolsOfHW (D n : ℕ) (H : List ℕ) (allC : List Chr) (ys : List (List ℕ)) : List Sym :=
  let nz := allC.filter fun c => c != czero H
  (List.range n).flatMap fun r =>
    ((msets nz (r + 1)).filter (generates D H allC)).flatMap fun β =>
      ys.map fun Y => { H := H, Y := Y, β := β }

theorem symbolsOfH_eq (T : GTab) (D n : ℕ) (H : List ℕ) :
    T.symbolsOfH D n H = symbolsOfHW D n H (T.chars D H) (T.ysOf H) := rfl

theorem symbolsOfH_stage {T : GTab} {D n : ℕ} {H : List ℕ} {cs : List Chr} {ys : List (List ℕ)}
    {out : List Sym} (hc : T.chars D H = cs) (hy : T.ysOf H = ys)
    (h : symbolsOfHW D n H cs ys = out) : T.symbolsOfH D n H = out := by
  rw [symbolsOfH_eq, hc, hy, h]

theorem symbols_eq (T : GTab) (n : ℕ) :
    T.symbols n = (T.subgroups.filter fun H => H != [T.one] && T.isAbelian H).flatMap
      (T.symbolsOfH T.exponent n) := rfl

/-- Staged `symbols`: the subgroups, the exponent and the abelian subgroups `≠ 1` are literals. -/
theorem symbols_stage {T : GTab} {n D : ℕ} {subs abs : List (List ℕ)} {out : List Sym}
    (hs : T.subgroups = subs) (hD : T.exponent = D)
    (ha : (subs.filter fun H => H != [T.one] && T.isAbelian H) = abs)
    (h : abs.flatMap (T.symbolsOfH D n) = out) : T.symbols n = out := by
  rw [symbols_eq, hs, hD, ha, h]

/-- `flatMap` computed piece by piece: a `Forall₂` of the pieces. -/
theorem flatMap_stage {α β : Type} (f : α → List β) :
    ∀ (l : List α) (cs : List (List β)), List.Forall₂ (fun a c => f a = c) l cs →
      l.flatMap f = cs.flatten
  | [], [], _ => rfl
  | a :: l, c :: cs, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp h
    rw [List.flatMap_cons, flatMap_stage f l cs h2, List.flatten_cons, h1]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h


/-! ## One `joinStep`, piece by piece (bounds the kernel's working set to one subgroup at a time) -/

/-- The new subgroups that `joinStep` derives from the known subgroup `p`. -/
def newOf (T : GTab) (reps : List ℕ) (p : GSub) : List GSub :=
  reps.filterMap fun c =>
    if p.2.contains c then none else some (p.1 ++ [c], T.closure (p.1 ++ [c]))

/-- What `joinStep` does with the list `S ++ new`: sort lexicographically and drop repetitions. -/
def joinFinish (l : List GSub) : List GSub :=
  GTab.joinStep.dedup (l.foldr (fun p acc => insertBy (fun a b => lexLt a.2 b.2) p acc) [])

theorem joinStep_eq (T : GTab) (reps : List ℕ) (S : List GSub) :
    T.joinStep reps S = joinFinish (S ++ S.flatMap (newOf T reps)) := rfl

theorem joinStep_stage {T : GTab} {reps : List ℕ} {S S' : List GSub} {cs : List (List GSub)}
    (hc : List.Forall₂ (fun p c => newOf T reps p = c) S cs) (h : joinFinish (S ++ cs.flatten) = S') :
    T.joinStep reps S = S' := by
  rw [joinStep_eq, flatMap_stage _ _ _ hc, h]

theorem joinStep_length_stage {T : GTab} {reps : List ℕ} {S : List GSub} {cs : List (List GSub)}
    (hc : List.Forall₂ (fun p c => newOf T reps p = c) S cs)
    (h : ((joinFinish (S ++ cs.flatten)).length == S.length) = true) :
    ((T.joinStep reps S).length == S.length) = true := by
  rw [joinStep_eq, flatMap_stage _ _ _ hc]; exact h

/-! ## `dropTrivialRows`, group by group -/

/-- One step of the repetition-dropping fold of `dropTrivialRows`. -/
def dedupStep (acc : List SparseRow) (r : SparseRow) : List SparseRow :=
  if acc.contains r then acc else acc ++ [r]

/-- `dropTrivialRows` of the concatenation of the lists `cs`, continued from the accumulator `acc`. -/
def dedupRun (acc : List SparseRow) (cs : List (List SparseRow)) : List SparseRow :=
  ((cs.flatten.map SparseRow.normalize).filter fun r => !r.isEmpty).foldl dedupStep acc

theorem dropTrivialRows_eq (cs : List (List SparseRow)) :
    dropTrivialRows cs.flatten = dedupRun [] cs := rfl

theorem dedupRun_append (acc : List SparseRow) (c1 c2 : List (List SparseRow)) :
    dedupRun acc (c1 ++ c2) = dedupRun (dedupRun acc c1) c2 := by
  simp [dedupRun, List.flatten_append, List.map_append, List.filter_append, List.foldl_append]

/-! ## Relations -/

/-- The relations contributed by one symbol: (C), (V), (B2). -/
def chunk (T : GTab) (D : ℕ) (syms : List Sym) (s : Sym) : List SparseRow :=
  T.relC syms s ++ relV D syms s ++ relB2 D syms s

theorem relationRows_eq (T : GTab) (n : ℕ) :
    T.relationRows n = dropTrivialRows ((T.symbols n).flatMap (chunk T T.exponent (T.symbols n))) := rfl

theorem relationRows_stage {T : GTab} {n D : ℕ} {syms : List Sym} {cs : List (List SparseRow)}
    {out : List SparseRow} (hs : T.symbols n = syms) (hD : T.exponent = D)
    (hc : List.Forall₂ (fun s c => chunk T D syms s = c) syms cs)
    (h : dropTrivialRows cs.flatten = out) : T.relationRows n = out := by
  rw [relationRows_eq, hs, hD, flatMap_stage _ _ _ hc, h]

end GTab

end SNFCert.BC
