import SNFCert.BC.Char
import SNFCert.Presentation

/-!
# `BC_n(G)` from the direct definition (task C2, Step B, part 3)

Mathematics: Tschinkel–Yang–Zhang arXiv:2112.12801 §4 (after Kresch–Tschinkel Def. 8.1),
as written in `docs/spec/bc_definition.md` §1.  Computation: `docs/spec/bc_definition.md` §2.

* a **symbol** is `(H, Y, β)` : `H ≠ 1` abelian, `H ≤ Y ≤ Z_G(H)`, `β` a multiset of `1..n`
  nonzero characters of `H` generating `H^∨`;
* `symbols T n` lists them (= the generators of `SC_n(G)`, one column each);
* `relationRows T n` lists the relations (C) for **all** `g ∈ G`, (V), (B2) with the `Θ₂` term;
* `BCModel n E := ℤ^{#symbols} / ⟨relations⟩`.
-/

namespace SNFCert.BC

open SNFCert

/-- **REVIEW:** a symbol `(H, Y, β)`. `H`, `Y` are sorted index lists; `β` is the *sorted* list
(multiset) of characters of `H` (sorted lexicographically). -/
structure Sym where
  H : List ℕ
  Y : List ℕ
  β : List Chr
  deriving BEq

/-- Multisets of size `r` from `L`, as non-decreasing sublists (with repetition). -/
def msets {α : Type} (L : List α) : ℕ → List (List α)
  | 0 => [[]]
  | r + 1 => L.tails.flatMap fun t =>
      match t with
      | [] => []
      | x :: _ => (msets t r).map (x :: ·)

/-- Remove the element at position `i`. -/
def eraseAt {α : Type} : List α → ℕ → List α
  | [], _ => []
  | _ :: t, 0 => t
  | x :: t, i + 1 => x :: eraseAt t i

/-- Replace the element at position `i` by `v`. -/
def setAt {α : Type} : List α → ℕ → α → List α
  | [], _, _ => []
  | _ :: t, 0, v => v :: t
  | x :: t, i + 1, v => x :: setAt t i v

namespace GTab

/-- Sort a multiset of characters. -/
def sortChrs (bs : List Chr) : List Chr := sortBy lexLt bs

/-- **REVIEW:** `β` generates `H^∨`: the subgroup of `H^∨` spanned by `β` contains all characters. -/
def generates (D : ℕ) (H : List ℕ) (allChars : List Chr) (β : List Chr) : Bool :=
  let S := charSpan D H β
  allChars.all S.contains

/-- **REVIEW:** the symbols `(H, Y, β)` with the given abelian `H ≠ 1`, `n` the bound on `|β|`. -/
def symbolsOfH (T : GTab) (D n : ℕ) (H : List ℕ) : List Sym :=
  let allC := T.chars D H
  let nz := allC.filter fun c => c != czero H
  let ys := T.ysOf H
  (List.range n).flatMap fun r =>
    ((msets nz (r + 1)).filter (generates D H allC)).flatMap fun β =>
      ys.map fun Y => { H := H, Y := Y, β := β }

/-- **REVIEW:** all symbols of `SC_n(G)`: `H ranges over the abelian subgroups `≠ 1`. -/
def symbols (T : GTab) (n : ℕ) : List Sym :=
  let D := T.exponent
  (T.subgroups.filter fun H => H != [T.one] && T.isAbelian H).flatMap (T.symbolsOfH D n)

/-- Column of a symbol (`= #symbols` if it is not a symbol, which `relationRows_inRange` rules out). -/
def colOf (syms : List Sym) (s : Sym) : ℕ := syms.idxOf s

/-! ### Relations -/

/-- **REVIEW (C):** for each `g ∈ G` and each symbol: `(H,Y,β) − (gHg⁻¹, gYg⁻¹, β^g) = 0`. -/
def relC (T : GTab) (syms : List Sym) (s : Sym) : List SparseRow :=
  T.elems.map fun g =>
    let s' : Sym := { H := T.conjSub g s.H, Y := T.conjSub g s.Y,
                      β := sortBy lexLt (s.β.map (T.conjChr g s.H)) }
    [(colOf syms s, 1), (colOf syms s', -1)]

/-- **REVIEW (V):** `(H,Y,β) = 0` if `b_i + b_j = 0` for two different positions `i < j`. -/
def relV (D : ℕ) (syms : List Sym) (s : Sym) : List SparseRow :=
  let r := s.β.length
  let vanishes := (List.range r).any fun i => (List.range r).any fun j =>
    decide (i < j) && (cadd D (s.β.getD i []) (s.β.getD j []) == czero s.H)
  if vanishes then [[(colOf syms s, 1)]] else []

/-- **REVIEW (B2):** for every pair of positions `i < j` of the sorted `β`:
* `b_i = b_j`: `(H,Y,β) − (H,Y,β∖{b_j}) = 0`  (paper (4.1));
* `b_i ≠ b_j`, `δ = b_i − b_j`, `β₁ = β[b_i := b_i − b_j]`, `β₂ = β[b_j := b_j − b_i]`,
  `H̄ = ker δ`: `(H,Y,β) − (H,Y,β₁) − (H,Y,β₂)` if some `b_k ∈ ⟨δ⟩`, and otherwise
  `(H,Y,β) − (H,Y,β₁) − (H,Y,β₂) − (H̄,Y,β|_{H̄})` (the `Θ₂` term, paper (4.2)). -/
def relB2 (D : ℕ) (syms : List Sym) (s : Sym) : List SparseRow :=
  let r := s.β.length
  let col := colOf syms s
  (List.range r).flatMap fun i => (List.range r).flatMap fun j =>
    if i < j then
      let bi := s.β.getD i []
      let bj := s.β.getD j []
      if bi == bj then
        [[(col, 1), (colOf syms { s with β := eraseAt s.β j }, -1)]]
      else
        let δ := csub D bi bj
        let s1 : Sym := { s with β := sortBy lexLt (setAt s.β i δ) }
        let s2 : Sym := { s with β := sortBy lexLt (setAt s.β j (csub D bj bi)) }
        let base : SparseRow := [(col, 1), (colOf syms s1, -1), (colOf syms s2, -1)]
        let span := charSpan D s.H [δ]
        if s.β.any span.contains then [base]
        else
          let Hbar := s.H.filter fun x => Chr.val s.H δ x == 0
          let s3 : Sym := { H := Hbar, Y := s.Y,
                            β := sortBy lexLt (s.β.map (restrictChr s.H Hbar)) }
          [base ++ [(colOf syms s3, -1)]]
    else []

/-- **REVIEW:** all relations of `BC_n(G)` as sparse rows: (C) for every `g ∈ G`, (V) and (B2).
Rows are normalised (repeated columns merged, zero coefficients removed) and rows that are
identically zero (e.g. (C) with `g` fixing the symbol: `s = s`) are dropped: they impose nothing. -/
def relationRows (T : GTab) (n : ℕ) : List SparseRow :=
  let syms := T.symbols n
  let D := T.exponent
  dropTrivialRows (syms.flatMap fun s => T.relC syms s ++ relV D syms s ++ relB2 D syms s)

end GTab

/-- **REVIEW — the group `BC_n(G)`.** `ℤ^{#symbols}` modulo the relations of `relationRows`, for the
finite group `G` enumerated by `E`. -/
abbrev BCModel (n : ℕ) {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) : Type :=
  PresentedGroup (E.tab.relationRows n).length (E.tab.symbols n).length (E.tab.relationRows n)

end SNFCert.BC
