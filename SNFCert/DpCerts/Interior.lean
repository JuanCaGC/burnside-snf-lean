import SNFCert.Sparse.Defs
import SNFCert.Core

/-!
# The interior presentation `Q_p = B₂(ℤ/p)/(−1)` (task Dp-certs)

REVIEW (read this first).  `interiorMat p` below is the relation matrix of the abelian group `Q_p` described in
`docs/reports/research_theory_claude.md` §3.1 (an UNREVIEWED hand-written research report), for an odd prime `p`:

* generators `y_{a,b}` for `a, b ∈ ℤ/p`, both **non-zero** (for `p` prime this is the same as `gcd(a,b,p)=1` with both
  coordinates non-zero: the "interior" pairs), identified by `y_{a,b} = y_{b,a} = y_{−a,−b}`;
* relation (V): `y_{a,−a} = 0` for `a ≠ 0`;
* relation (B): `y_{a,b} = y_{a−b,b} + y_{a,b−a}` for all non-zero `a ≠ b` — **including `b = −a`** (the report warns that
  forgetting this case gives a different group).

What this file does NOT contain: any proof that `Q_p` is `BC₂(D_p)`.  That identification is `BC₂(D_p) = B₂(ℤ/p)/(−1)`
(report §3.1), which rests on Theorem 5.2 / Lemma 5.1 of the paper (arXiv:2112.12801; both proved in the abstract in `Roadmap/`, but not applied to `D_p`) and is **not proved here for general `D_p`**.
The theorems built on `interiorMat` (see `SNFCert/DpCerts/Certs.lean`) are statements about THIS presentation only.
-/

open SNFCert.Sparse

namespace SNFCert
namespace DpCerts

/-- The code of the pair `(a,b)` of residues `0 ≤ a,b < p`: `a·p + b` (injective on pairs of residues). -/
def code (p a b : ℕ) : ℕ := a * p + b

/-- `−a` as a residue in `[0,p)` (`0 ↦ 0`, `a ↦ p − a` otherwise), for `0 ≤ a < p`. -/
def negRes (p a : ℕ) : ℕ := (p - a) % p

/-- The representative of the orbit of `(a,b)` under swap `(a,b) ↦ (b,a)` and negation `(a,b) ↦ (−a,−b)`: the least code among
the four images `(a,b)`, `(b,a)`, `(−a,−b)`, `(−b,−a)`. -/
def canon (p a b : ℕ) : ℕ :=
  min (min (code p a b) (code p b a)) (min (code p (negRes p a) (negRes p b)) (code p (negRes p b) (negRes p a)))

/-- `c` is the code of an orbit representative with both coordinates non-zero. -/
def isGen (p c : ℕ) : Bool := (c / p != 0) && (c % p != 0) && (canon p (c / p) (c % p) == c)

/-- The generators of `Q_p`: the codes of the orbit representatives with both coordinates non-zero, in increasing order.  The
generator number `j` (column `j` of the matrix) is `y_{a,b}` with `(a,b) = (c / p, c % p)`, `c = (gens p)[j]`. -/
def gens (p : ℕ) : List ℕ := (List.range (p * p)).filter (isGen p)

/-- Column of the generator `y_{a,b}` (`a,b` non-zero residues): the position of the orbit representative in `gens p`. -/
def col (p a b : ℕ) : ℕ := (gens p).idxOf (canon p a b)

/-- Relations (V): one row `y_{a,−a} = 0` for each `a` with `0 < 2a < p` (the instances `a` and `p − a` give the same row, since
`y_{a,−a} = y_{−a,a}`). -/
def vRows (p : ℕ) : SparseMat :=
  (List.range p).filterMap fun a =>
    if 0 < a ∧ 2 * a < p then some [(col p a (p - a), (1 : ℤ))] else none

/-- Relations (B): one row `y_{a,b} − y_{a−b,b} − y_{a,b−a} = 0` for each generator `(a,b)` (orbit representative) with `a ≠ b`.
(The four instances `(a,b)`, `(b,a)`, `(−a,−b)`, `(−b,−a)` of one orbit give literally the same row; if two of the three columns
coincide the coefficients add up, because `SparseMat.toMat` sums the values stored in one column.) -/
def bRows (p : ℕ) : SparseMat :=
  (gens p).filterMap fun c =>
    if c / p = c % p then none
    else some [(col p (c / p) (c % p), (1 : ℤ)),
               (col p ((c / p + p - c % p) % p) (c % p), (-1 : ℤ)),
               (col p (c / p) ((c % p + p - c / p) % p), (-1 : ℤ))]

/-- REVIEW: all relations of `Q_p` as sparse rows `(column, coefficient)`: first the (V) rows, then the (B) rows.  Row `i` is the
relation `Σ coeff · y_col = 0`. -/
def interiorRows (p : ℕ) : SparseMat := vRows p ++ bRows p

/-- Number of generators of `Q_p` (columns). -/
def numGens (p : ℕ) : ℕ := (gens p).length

/-- Number of relations used (rows). -/
def numRows (p : ℕ) : ℕ := (interiorRows p).length

/-- REVIEW: the relation matrix of `Q_p` (rows = relations, columns = generators); the abelian group presented is
`Coker (interiorMat p) = ℤ^{numGens p} / rowspan`.  `p` is meant to be an odd prime (for composite `N` the interior pairs are those
with `gcd(a,b,N) = 1`, which this definition does not implement). -/
def interiorMat (p : ℕ) : Matrix (Fin (numRows p)) (Fin (numGens p)) ℤ :=
  SparseMat.toMat (numRows p) (numGens p) (interiorRows p)

/-! ## Sanity: the smallest case written out by hand (`p = 5`)

Generators (codes `5a+b`): orbits of non-zero pairs mod 5 are `{(1,1),(4,4)} ↦ 6`, `{(1,2),(2,1),(4,3),(3,4)} ↦ 7`,
`{(1,3),(3,1),(4,2),(2,4)} ↦ 8`, `{(1,4),(4,1)} ↦ 9`, `{(2,2),(3,3)} ↦ 12`, `{(2,3),(3,2)} ↦ 13`, so `gens 5 = [6,7,8,9,12,13]`
(`y₁₁, y₁₂, y₁₃, y₁₄, y₂₂, y₂₃`).  (V): `a = 1,2`: `y₁₄ = 0`, `y₂₃ = 0`.  (B) at `(1,2)`: `y₁₂ = y_{−1,2} + y_{1,1} = y₁₃ + y₁₁`
(`−1 = 4`, `y₄₂ = y₂₄ = y₁₃`): the row `[(1,1),(2,−1),(0,−1)]` (columns `1,2,0` = `y₁₂,y₁₃,y₁₁`); and so on.  The kernel confirms the full list: -/

theorem gens_five : gens 5 = [6, 7, 8, 9, 12, 13] := by decide +kernel

theorem interiorRows_five : interiorRows 5 =
    [[(3, 1)], [(5, 1)],
     [(1, 1), (2, -1), (0, -1)], [(2, 1), (4, -1), (1, -1)],
     [(3, 1), (2, -1), (2, -1)], [(5, 1), (1, -1), (1, -1)]] := by decide +kernel

/-! ## Transport from a certified file matrix to `interiorMat p`

`#snf_cert … target (interiorMat p)` makes the elaborator evaluate the target entry by entry with a fresh kernel cache for each
entry, so `interiorRows p` is recomputed `m·n` times; from `p = 13` on that exceeds the default heartbeat limit (measured, see
`docs/reports/Dp_certs.md`).  The route used for every `p` is therefore: (1) `#snf_cert` certifies the matrix `A` of the file,
(2) the kernel proves `toMat A = interiorMat p` with ONE evaluation of `interiorRows p` (`decide +kernel`), (3) this lemma moves the
isomorphism from `A` to `interiorMat p`.  The statement of the final theorems is about `interiorMat p` only. -/

/-- If a matrix `toMat m n rows` has the same entries as `interiorMat p` (with `m = numRows p`, `n = numGens p`), every
isomorphism `Coker (toMat m n rows) ≃+ X` gives one for `interiorMat p`. -/
theorem coker_interior_of_rows {p m n : ℕ} {X : Type} [Add X] (rows : SparseMat)
    (hm : numRows p = m) (hn : numGens p = n)
    (h : SparseMat.toMat m n rows = SparseMat.toMat m n (interiorRows p))
    (e : Nonempty (Coker (SparseMat.toMat m n rows) ≃+ X)) :
    Nonempty (Coker (interiorMat p) ≃+ X) := by
  subst hm hn
  have h' : SparseMat.toMat (numRows p) (numGens p) rows = interiorMat p := h
  rw [← h']
  exact e

end DpCerts
end SNFCert
