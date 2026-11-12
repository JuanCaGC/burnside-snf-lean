# Specification: `BC_n(G)` inside Lean (DRAFT — the statements belong to the student)

Status: **draft for the student's review.** Source of truth for the mathematics: Tschinkel–Yang–Zhang,
arXiv:2112.12801, §4 (Definition of `BC_n(G)`, after Kresch–Tschinkel Def. 8.1) — the *direct* definition,
not the Möbius-inverted Theorem 5.2. Source of truth for the computation: the public Julia function
`bc_direct` in `JuanCaGC/combinatorial-burnside-groups`, file `bc/BurnsideC.jl` (pinned commit `055d1b5`),
whose output on small groups is recorded in `certs/oracle/direct_symbols_*.txt` (see "Oracle").

Paper convention: **arXiv v1 (December 2021), `H ≠ 1`, `n ≥ 1`**. Degree `n = 0` and the trivial sector
of the 2024 version are out of scope. Current implementation status: [STATUS.md](../STATUS.md).

## 1. The definition (mathematical)
Let `G` be a finite group, `n ≥ 1`. For an abelian `H ≤ G`, `H^∨ = Hom(H, ℂ^×)` (written additively; `0` = trivial
character).

**Symbols.** Triples `s = (H, Y, β)` with
* `H ≤ G` abelian, `H ≠ 1`;
* `Y ≤ G` with `H ≤ Y ≤ Z_G(H)` (centraliser);
* `β = (b₁,…,b_r)`, `1 ≤ r ≤ n`, every `b_i ∈ H^∨ \ {0}`, and the `b_i` **generate** `H^∨`;
* `β` is a *multiset* (relation (O): reordering positions changes nothing).

(`H = 1` has no symbols: it has no nontrivial characters.) `SC_n(G)` is the free abelian group on these symbols.

**Relations.** `BC_n(G) = SC_n(G) / ⟨all relations below⟩`.
* **(C)** for every `g ∈ G`: `(H,Y,β) = (gHg⁻¹, gYg⁻¹, β^g)` where `b^g (h') = b(g⁻¹h'g)` for `h' ∈ gHg⁻¹`.
* **(V)** `(H,Y,β) = 0` if `b_i + b_j = 0` for two different positions `i ≠ j`.
* **(B2)** for every pair of positions `i < j` of (sorted) `β`:
  * if `b_i = b_j`:  `(H,Y,β) = (H,Y,β ∖ {b_j})`  (delete one copy; paper (4.1));
  * if `b_i ≠ b_j`: put `δ = b_i − b_j`, `β₁ =` `β` with `b_i := b_i − b_j`, `β₂ =` `β` with `b_j := b_j − b_i`, and
    `H̄ = ker δ ≤ H`.  Then
    * `(H,Y,β) = (H,Y,β₁) + (H,Y,β₂)`                         if some `b_k ∈ ⟨δ⟩`;
    * `(H,Y,β) = (H,Y,β₁) + (H,Y,β₂) + (H̄,Y,β|_{H̄})`      otherwise (the `Θ₂` term; paper (4.2)).
    Standard facts used: for characters `b, δ` of a finite abelian group `H`, `b|_{ker δ} = 0` iff `b ∈ ⟨δ⟩`, so
    `β|_{H̄}` has no zero entry exactly when no `b_k ∈ ⟨δ⟩`; it generates `H̄^∨` (restriction `H^∨ → H̄^∨` is
    onto); and `H̄ ≤ H ≤ Y ≤ Z_G(H) ≤ Z_G(H̄)`, so `(H̄,Y,β|_{H̄})` is a legal symbol.

## 2. Computational model (what to implement) — decision D1 below
Fix `D :=` the exponent of `G` (lcm of element orders). A **character** of an abelian `H ≤ G` is a function
`χ : H → ZMod D` with `χ(h h') = χ h + χ h'` (value `k` means `ζ_D^k`); every character of `H` has this form,
and `H^∨ ≅ {χ}` (it has exactly `|H|` elements — use this as a sanity check). Restriction to a subgroup is
restriction of the function; conjugation transport is composition with `c_g⁻¹`. Characters of `H` are stored as
the value list on `H`'s elements in a fixed canonical order, so equality is decidable.

Suggested pipeline (all computable, kernel-evaluable for `|G| ≤ 24`):
1. elements of `G` (`Equiv.Perm (Fin k)` for `S_k`, `Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)` for `C₂×S₃`;
   if Mathlib's `Perm` is too slow in the kernel, use permutations as image lists and prove an isomorphism to
   `Equiv.Perm (Fin k)` once, for statement fidelity);
2. all subgroups as `Finset G` (closure of cyclic subgroups under joins — complete and terminating), the abelian
   ones, centralisers, the `Y` between `H` and `Z_G(H)`;
3. all characters of each abelian `H`, multisets of ≤ `n` nonzero characters generating `H^∨`;
4. symbols → column indices; relations (C) (all `g ∈ G`), (V), (B2) → sparse integer rows;
5. `BCModel n E` for `E : GroupEnum G`: `(Fin ncols → ℤ) ⧸ rowSpan(relation matrix)` and the group theorem via an SNF certificate
   (producer untrusted: Python/Julia; checker: `SNFCert.Certificate` or the sparse checker of task C1).

## 3. Oracle (differential testing against Julia) — must match
Recorded from `bc_direct` (`scripts/direct_stats.jl`, `scripts/export_direct_symbols.jl`):

| group, n | #symbols | `BC_n(G)` | oracle file |
|---|---|---|---|
| `C₃`, 2 | 5 | ℤ | `certs/oracle/direct_symbols_C3_n2.txt` |
| `C₃`, 3 | 9 | 0 | – |
| `C₄`, 2 | 11 | ℤ | – |
| `S₃`, 2 | 11 | ℤ/2 | `certs/oracle/direct_symbols_S3_n2.txt` |
| `S₃`, 3 | 18 | 0 | `certs/oracle/direct_symbols_S3_n3.txt` |
| `D₅` (order 10), 2 | 24 | (ℤ/2)² | – |
| `S₄`, 2 | 107 | (ℤ/2)³ | `certs/oracle/direct_symbols_S4_n2.txt` |
| `C₂×S₃`, 2 | 68 | (ℤ/2)⁵ × ℤ/4 | `certs/oracle/direct_symbols_C2xS3_n2.txt` |

(Julia's relation counts are 4, 18, 10, 24, 59, 52, 270, 150 in the same order; they are *not* an oracle because
Julia imposes (C) only for generators of `G`. The row **lattice** must agree: same cokernel, and for the files
above the same symbols.)

Oracle file format: one symbol per line,
`H=<perm,…> | Y=<perm,…> | B=<table,…>` with permutations as 1-based image lists (space separated), `H` and `Y`
sorted lexicographically by image list, `B` = sorted multiset of characters, each character = its values (integers
mod `D`, `D` = exponent of `G`) on the elements of `H` in the listed order. A Lean `#eval` that prints the same
format lets `diff <(sort ours) <(grep -v '^#' oracle | sort)` decide exact equality.

## 4. Decisions the student has to make (defaults in bold)
* **D1** model: **computational model + differential tests (this spec)** vs. abstract Mathlib definition
  (`Subgroup`, `AddChar`/`MonoidHom` to `Circle`) with a bridge theorem. The abstract statement is the more
  convincing one (implemented: `Sym`, `FreeSym`, `relBC` in `SNFCert/Roadmap/Thm52Sym.lean` and
  `SNFCert/Roadmap/Thm52Conj.lean`; `bridge_general` in `SNFCert/Roadmap/BridgeGeneral.lean`
  links it to the model for every `GroupEnum`). Student review of the definitions remains pending.
* **D2** (C) for **all `g ∈ G`** (faithful to the paper) vs. generators only (smaller matrix).
* **D3** characters as functions to `ZMod D`, `D = exponent(G)` (**yes**), vs. coordinates in a chosen
  decomposition of `H` (as Julia does).
* **D4** keep (B2) *with* the `Θ₂` term exactly as in paper (4.2) (**yes**; without it one gets `BC′_n`, Theorem 5.2's
  intermediate object).
* **D5** targets: **`S₃` → `S₄` → `C₂×S₃`** and `n = 2`.

## 5. Tiers (what "done" means)
* Tier 1 (must): model + symbol-set equality with the oracle for `S₃` (n = 2, 3) + `BCModel 2 S₃ ≃+ ZMod 2`
  proved in Lean from the model (certificate-checked).
* Tier 2: same for `S₄` (needs the sparse checker of task C1) and `C₂×S₃`, `n = 2`.
* Tier 3: a declarative (mathematical) statement of the relations plus a proof that the executable relation list
  generates exactly them; or the comparison with Theorem 5.2's presentation for one case.
