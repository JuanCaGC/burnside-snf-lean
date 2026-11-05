import SNFCert.BC.Stage.S4

/-!
# R1 experiment: cost of the table lookup `T.mul` in the subgroup-closure theorems (NOT imported by the root)

`GTab.mul T i j = (T.tab.getD i []).getD j 0` walks two lists: ≈ i + j kernel steps.  Here the same closure/`newOf` is
re-implemented with the table stored as a Braun tree of Braun trees (O(log) lookup), `T.one` given as a literal, and
timed on the third `joinStep` round of S₄ (the most expensive block of `Stage/S4.lean`).  Equality with the model's result is
checked by comparing with the model's literal `nws3`.  `closureB`/`newOfB` are *copies* with `T.mul` replaced; no proof that they
agree with `GTab.closure` for arbitrary tables is attempted here.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option profiler true
set_option profiler.threshold 500

namespace R1
open SNFCert SNFCert.BC SNFCert.BC.Stage.S4

inductive BT (α : Type) where
  | leaf : BT α
  | node : α → BT α → BT α → BT α

def altSplit {α : Type} : List α → List α × List α
  | [] => ([], [])
  | x :: r => ((x :: (altSplit r).2), (altSplit r).1)

def BT.ofListF {α : Type} : ℕ → List α → BT α
  | 0, _ => .leaf
  | _ + 1, [] => .leaf
  | f + 1, x :: xs => .node x (BT.ofListF f (altSplit xs).1) (BT.ofListF f (altSplit xs).2)

def BT.get {α : Type} (d : α) : BT α → ℕ → α
  | .leaf, _ => d
  | .node v lt rt, i => if i = 0 then v else if i % 2 = 1 then lt.get d (i / 2) else rt.get d (i / 2 - 1)

def tabB (tab : List (List ℕ)) : BT (BT ℕ) :=
  BT.ofListF tab.length (tab.map fun r => BT.ofListF r.length r)

def mulB (tt : BT (BT ℕ)) (i j : ℕ) : ℕ := ((tt.get (BT.leaf) i).get 0 j)

def closureB (tt : BT (BT ℕ)) (size one : ℕ) (gens : List ℕ) : List ℕ :=
  go size [one]
where
  go : ℕ → List ℕ → List ℕ
    | 0, S => S
    | f + 1, S =>
      let S' := (List.range size).filter fun y =>
        S.contains y || S.any fun x => gens.any fun g => mulB tt x g == y
      if S'.length == S.length then S else go f S'

def newOfB (tt : BT (BT ℕ)) (size one : ℕ) (reps : List ℕ) (p : GTab.GSub) : List GTab.GSub :=
  reps.filterMap fun c =>
    if p.2.contains c then none else some (p.1 ++ [c], closureB tt size one (p.1 ++ [c]))

def ttS4 : BT (BT ℕ) := tabB tabL

#eval (S2.map (newOfB ttS4 24 0 reps)) == nws3
#eval (S2.map (GTab.newOf T reps)) == nws3

theorem bench_tree : S2.map (newOfB ttS4 24 0 reps) = nws3 := by decide +kernel
theorem bench_list : S2.map (GTab.newOf T reps) = nws3 := by decide +kernel

end R1
