# B3 — Character bridge: `T.chars` (ℤ/D-valued lists) ↔ homomorphisms `H → Circle` (branch `claude/b3-char-bridge-0b35d7`)

Labels: **PROVED** = `lake env lean SNFCert/Roadmap/CharBridge.lean` green, no `sorry`, `#print axioms` = `propext, Classical.choice, Quot.sound`
(printed at the end of the file). **MEASURED** = a number I ran. **READ** = checked by reading only. **NOT DONE** = not attempted.
Written by Claude (AI-assisted); definitions/statements with a `REVIEW:` docstring are for the student to read.

## Result in one paragraph
All three items (a) soundness, (b) injectivity, (c) **completeness of `T.chars`** are **PROVED in general**, i.e. for the table `E.tab` of an
*arbitrary* enumerated finite group `E : GroupEnum G` and every Lean subgroup `Hs ≤ G` whose index list is `H` — not only for concrete groups.
This closes "item 1 of C9's T4" for characters. File: `SNFCert/Roadmap/CharBridge.lean` (≈1080 lines incl. docstrings; the analysis of the
enumeration `greedyGens`/`valueTuples`/`extendVals` that (c) needs is ≈ 450 lines). It sits in lib `SNFCertScale`, imports `SNFCert.BC.*` and
B1's `Pontryagin`; `check_layers.py` OK. No existing statement was touched; `BridgeS3.lean` (B2) was not touched.

## What was proved
| item | Lean name | status |
|---|---|---|
| `toCircle E D H χ : G → Circle`, `= ζ_D ^ χ(g)` on `H`, `1` off `H` (`ζ_D = Circle.exp(2π/D)`) | `toCircle`, `zeta` (REVIEW) | def |
| link list ↔ Lean subgroup: `H` nodup, in range, `g ∈ Hs ↔ idx g ∈ H` | `IsListOf` (REVIEW) | def |
| (a) `isHom T D H χ = true` ⇒ `IsChr Hs (toCircle χ)` (R7's encoding) | `toCircle_isChr`, `toCircle_isChr_of_mem_chars` | PROVED, general |
| (b) `isHom` lists with equal `toCircle` are equal lists | `toCircle_injective` | PROVED, general |
| (c) every `b` with `IsChr Hs b` is `toCircle χ`, `χ ∈ T.chars T.exponent H` | `toCircle_surjective` | PROVED, general |
| (c) in hom form: every `f : Hs →* Circle` (extended by 1, `extHom`) | `exists_model_char_of_hom`, `extHom_isChr`, `extHom_hom` | PROVED |
| bijection model chars ↔ `Hs →* Circle` (as a finset: `(T.chars D H).toFinset.card = Nat.card (Hs →* Circle)`) | `card_chars_eq_natCard` | PROVED, any `Hs` |
| abelian `H`: `(T.chars D H).toFinset.card = |H|` (uses B1 `natCard_hom_circle`) | `card_chars_eq_length` | PROVED, general |
| `H ∈ T.subgroups` ⇒ `IsSubList` (incl. `1 ∈ H`, which `subgroups_spec` did not state) and ∃ Lean subgroup `Hs` with `IsListOf E H Hs` | `subgroups_isSubList`, `exists_subgroup_of_mem_subgroups`, `exists_subgroup_of_isSubList` | PROVED |
| (a)(b)(c) together for every `H ∈ T.subgroups` | `chars_bridge` | PROVED |
| table level: for a hom `v : H → ℤ/D` on a subgroup list, `H.map v ∈ T.chars D H` | `map_mem_chars` (+ `greedyGens_spec`, `extendVals_eq`, `valueTuples_mem`, `order_spec`) | PROVED |
| `S₃`, `C₃`: `chars` has no repeats and exactly `|H|` entries for every abelian `H ∈ subgroups` (`decide +kernel`), hence `#chars = Nat.card (Hs →* Circle) = |H|` | `s3_charsCountNodup`, `c3_charsCountNodup`, `s3_chars_count`, `c3_chars_count`, `s3_chars_sizes` | PROVED (kernel) |

Numbers (MEASURED, `#eval`/`decide`): abelian subgroups of S₃ have (|H|, #chars) = (1,1),(2,2),(2,2),(3,3),(2,2); C₃: (1,1),(3,3); `S₃.exponent = 6`.

## Method of (c) (so it can be explained)
1. *Circle side.* A character `b` of `Hs` has `b(g)^D = b(g^D) = 1` because `D = T.exponent` is a multiple of every element order and
   `g^D = 1` (`pow_exponent`); so `b(g) = ζ_D^k`, `k < D` (`exists_zeta_pow` from `Complex.isPrimitiveRoot_exp`). Choosing `k` gives `v : ℕ → ℕ`
   on indices; additivity mod `D` follows from `zeta_pow_eq_iff` (`orderOf ζ_D = D`).
2. *Orders.* `T.order x` is computed with fuel `|G|`; `order_spec` proves `x^(order x) = 1` in the table *using* `orderOf g ≤ |G|` (Mathlib), i.e. that
   the fuel suffices. So the filter `ord(g)·v ≡ 0 (mod D)` of `valueTuples` keeps `v|gens`.
3. *Generators.* `greedyGens_spec`: the greedy set lies in `H` and every `h ∈ H` is `Reach`able from it (fold invariant "second component = set of
   reachable elements").
4. *Extension.* `extendVals_eq`: the breadth-first closure with fuel `|H|` reaches all of `H` and assigns `v h` (invariant: first components distinct,
   second = `v` of first; `go_closed` mimics `closure_go_spec`: either the round adds an element, bounded by `|H|`, or it is a fixpoint).
5. *Filtering/sorting.* The resulting list `H.map v` is `isHom`, survives `sortBy` (`mem_sortBy`) and `dedupAdj` (`mem_dedupAdj_of_mem`).

## Scope and caveats (honest)
* (a)(b)(c) are statements about `T = E.tab` for `E : GroupEnum G` and a *given* `Hs` (or `H ∈ T.subgroups`). They do **not** say every subgroup of `G`
  is in `T.subgroups` — that is B4. With `IsListOf` B4 only has to show `∀ Hs, ∃ H ∈ T.subgroups, IsListOf E H Hs`.
* I did not prove `(T.chars D H).Nodup` in general (it needs sortedness of the insertion sort); the counting statement is via `toFinset`. For
  concrete groups `Nodup` is a `decide +kernel` check (`charsCountNodupOK`).
* The identification `ℤ/D ≅ μ_D` depends on the generator `ζ_D = exp(2πi/D)` (a choice, as the plan warned); it is fixed in `zeta`.
* `D = T.exponent` is the exponent of the whole group `G` (as in the model), not of `H`: characters of `H` take values in `μ_D ⊇ μ_{exp H}`; this
  is why every `b` is covered (values are `D`-th roots of unity).
* READ only: R7's `IsChr` (`1` off `Hs`, multiplicative on `Hs`) coincides with the paper's `H^∨ = Hom(H, ℂ^×)` (values of finite-group characters
  lie in `Circle`).
* Build: file alone 30–65 s (MEASURED, 1 Lean process). One dead end: first `extHom` used an undecidable `dite` (needed `open scoped Classical in`).

## What B4 and B6 still need
* **B4** (completeness of `T.subgroups`): `∀ Hs : Subgroup G, ∃ H ∈ E.tab.subgroups, IsListOf E H Hs` (and then `chars_bridge` applies to `Hs`).
  Everything for the *converse* direction (list ⇒ subgroup) is here (`exists_subgroup_of_isSubList`).
* **B6** (assembly `FreeSym ⧸ rel ≃ BCModel`): this file gives the character set of one `H`. Still NOT DONE and needed there:
  1. `toCircle (csub D a b) = toCircle a * (toCircle b)⁻¹` (and `cadd`, `cneg`, `czero ↦ 1`) for `isHom` lists;
  2. `toCircle (restrictChr H K b) = res Ks (toCircle b)` (restriction), and `conjChr` ↔ conjugation;
  3. the multiset `s.β` of a model symbol ↦ `Multiset (G → Circle)` and `GTab.generates`/`charSpan` ↔ `Sym.gen` (B1 `Sym.generates` gives the other side);
  4. `side_condition_iff` (C9 T3) already relates `charSpan` with restriction-to-kernel zero entries; items 1–2 transport it to `lemmaB`.
