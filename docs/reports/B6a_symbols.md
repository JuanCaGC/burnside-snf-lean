# B6a — the symbols of the model are the symbols of the paper, for an arbitrary enumerated group (branch `claude/b6a-symbols-fa36a3`)

Labels: **PROVED** = the file compiles, no `sorry`, `#print axioms` = `propext, Classical.choice, Quot.sound` (printed at the end of
each file; `mem_symbols_iff` prints a subset). **MEASURED** = a number I ran. **READ** = checked by reading only. **NOT DONE** = not attempted.
Written by Claude (AI-assisted); definitions/statements with a `REVIEW:` docstring are for the student to read.

## Result in one paragraph
**PROVED, in general, no restriction on `G`, `n`:** for every `E : GroupEnum G` and every `n`, the list of symbols of the executable model
`E.tab.symbols n` is in bijection with R7's abstract symbols `Thm52.Sym G n`:

```lean
noncomputable def symbolsEquiv (E : GroupEnum G) (n : ℕ) : {s // s ∈ E.tab.symbols n} ≃ Thm52.Sym G n
theorem symbols_nodup (E) (n) : (E.tab.symbols n).Nodup
theorem card_symbols  (E) (n) : (E.tab.symbols n).length = Nat.card (Thm52.Sym G n)
```
The dictionary is the relation `Rel E n s t` (REVIEW docstring): `IsListOf E s.H t.H ∧ IsListOf E s.Y t.Y ∧ t.β = {toCircle χ | χ ∈ s.β}`;
`symOfModel hs` is the (unique) `t` with `Rel E n s t`. The abstract `Sym` fields `H ≤ Y ≤ Z(H)`, `card_pos`, `card_le`, `ne_one`, `gen`
correspond to the conditions in `GTab.symbols` as explained in the table below. No hypothesis such as `0 < n` is needed: for `n = 0`, and for the
trivial group, **both** sides are empty (the abstract side because `card_pos` and `card_le` contradict `n = 0`, and `ne_one` + `card_pos` force `H ≠ 1`).
This closes the symbols-level gap named in the audit (the model and Theorem 5.2 now talk about the same set of generators); the
*relations* and the assembly of the group iso are B6b/B6c (see the last section).

Files (lib `SNFCertScale`, `SNFCert.Roadmap.+`, `check_layers.py` OK): `SNFCert/Roadmap/SymBridge.lean` (577 lines, ingredients),
`SymBridge2.lean` (307, main theorem + nodup + cardinality), `SymBridgeS3.lean` (84, sanity on S₃/C₃, imports B2's `BridgeS3`).
Registered in `SNFCert.lean`. No existing statement or definition was touched.

## What was proved
| item | Lean name | status |
|---|---|---|
| `lexLt` is a total order on `Chr`; `sortBy lexLt` is sorted and a permutation; `dedupAdj` of a sorted list is strictly sorted; `T.chars` is strictly sorted (hence `Nodup`) | `LeC`, `LtC`, `sortBy_sorted`, `sortBy_perm`, `pairwise_dedupAdj`, `chars_sorted` | PROVED |
| `msets L r` for strictly sorted `L` = non-decreasing lists of length `r` with entries in `L` | `mem_msets_iff` | PROVED |
| `msets` has no repeated entry (for `Nodup L`) | `nodup_msets` | PROVED |
| `cadd` ↔ product: `toCircle (cadd a b) = toCircle a * toCircle b`; `isHom` closed under `cadd`; `czero` ↦ `1` | `toCircle_cadd`, `isHom_cadd`, `isHom_czero`, `toCircle_czero` | PROVED |
| every `isHom` list is in `T.chars` (B3 surjective + injective) ; `chrOf` = left inverse of `toCircle` | `mem_chars_of_isHom`, `chrOf`, `chrOf_spec`, `chrOf_tc` | PROVED |
| `charSpan` with several generators is closed under adding generators after `\|H\|` rounds (fuel analysis: `\|H^∨\| = \|H\|`) | `go_closed`, `go_pred`, `go_sub` | PROVED |
| **generation**: `GTab.generates D H (chars D H) β = true ↔` trivial common kernel of `β`'s images (R7's `Sym.gen`) | `generates_iff` | PROVED |
| unfolded membership in `T.symbols n` | `mem_symbols_iff`, `mem_ysOf` | PROVED |
| every model symbol has an abstract partner / every abstract symbol has a model partner / partner is unique / model symbol determined by partner | `exists_rel`, `exists_model`, `rel_fun`, `rel_inj` | PROVED |
| **bijection** | `symbolsEquiv` (`Equiv.ofBijective`) | PROVED |
| `T.symbols n` is duplicate free; `length = Nat.card (Sym G n)` | `symbols_nodup`, `card_symbols` | PROVED |
| `S₃`, `n = 2`: 11 symbols, `Nat.card (Sym S₃ 2) = 11` (= B2's `Fin 11 ≃ Sym S₃ 2`); `C₃`, `n = 2`: 5 | `s3_symbols_length`, `c3_symbols_length`, `natCard_sym_S3`, `natCard_sym_C3`, `natCard_sym_S3_B2` | PROVED (kernel) |
| `S₃`: the general `symOfModel` of column `j` **is** B2's hand-built `φ j` | `symOfModel_eq_phi` (+ `ch_eq_tc`, `isListOf_Hk`, `rel_phi`) | PROVED |

## How each model condition matches the abstract field (the part for the student to read)
| model (`GTab.symbols`, `Model.lean`) | abstract (`Thm52.Sym`, `Thm52Sym.lean`) | where |
|---|---|---|
| `H ∈ T.subgroups` | a Lean subgroup `t.H` with `IsListOf E H t.H` (B3 soundness, B4 completeness; the sorted list of a subgroup is unique: `listOf_list_unique`) | `exists_subgroup_of_mem_subgroups`, `subgroups_complete` |
| `H != [one]`, `isAbelian H` | `t.H` commutative (`Sym.comm`, from `H ≤ Y ≤ Z(H)`) and nontrivial (some `b ∈ β` is `≠ 1`, so some `x ∈ H` has `b x ≠ 1`) | `isAbelian_of_comm`, `exists_model` |
| `Y ∈ ysOf H` (`subsetB H Y`, `subsetB Y (cent H)`) | `hHY : H ≤ Y`, `hY : Y ≤ centralizer H` (`T.cent` computed with `idx_mul` + `idx_inj`) | `mem_ysOf`, `exists_rel`, `exists_model` |
| `β ∈ msets nz (r+1)`, `r < n` | `β : Multiset`, `card_pos` (`0 < r+1`), `card_le` (`r+1 ≤ n`); the multiset ↔ the unique sorted list (`sortBy_perm`, `sortBy_sorted`, `mem_msets_iff`) | `mem_msets_iff` |
| `nz = chars.filter (≠ czero H)` | `isChr : ∀ b ∈ β, IsChr H b` (B3 `toCircle_isChr`) and `ne_one` (`toCircle czero = 1`, `toCircle` injective) | `nz_props`, `exists_rel` |
| `generates D H allC β` (`allC ⊆ charSpan D H β`) | `gen : ∀ x ∈ H, (∀ b ∈ β, b x = 1) → x = 1` | `generates_iff` |

## Proof route and what was non-obvious
* **Sorted list ↔ multiset.** All of (3) of the brief reduces to: `T.chars` is strictly sorted (`insertBy` sort + `dedupAdj`), and `msets L r` is *exactly* the set of
  sorted lists over `L` (`mem_msets_iff`, proved by a double induction on `r` and `L` using the recursion `msets (a::L) (r+1) = (a ::) '' msets (a::L) r ++ msets L (r+1)`).
  Then a multiset of characters has a unique preimage (two sorted permutations are equal: `List.Perm.eq_of_pairwise` + `LeC.antisymm`), and `chrOf` (a left inverse of
  `toCircle`, by choice) turns `toCircle`-equal multisets into permuted lists. No new fact about `sortBy`/`msets` existed in `Clean.lean`, `Declarative.lean`, `SymbolFacts.lean`
  beyond `mem_sortBy` and `mem_msets` (membership only); everything in §1 of `SymBridge.lean` is new (≈ 180 lines).
* **Generation was the hard part (≈ 200 lines).** `charSpan D H β` is an iteration (`go`) that adds `β_i` to every member until nothing new appears, with `|H|` rounds of
  fuel. `generates_iff` needs (i) the result is closed under adding each `β_i` — proved by a *semantic fuel argument*: the members are nodup `isHom` lists, there are at most
  `|H|` such lists (`card_chars_eq_length`, B3 + B1), so either a round adds nothing (fixpoint) or the list grows by one, and after `|H|` growths it is all of `H^∨`
  (`go_closed`, abstract in the predicate `Q = isHom`); (ii) `⇒`: by Pontryagin (`exists_hom_circle_ne_one`) a nontrivial `x` in the common kernel is detected by some
  character, which is in `chars`, hence in the span, hence trivial on `x` (soundness of the span: `go_pred`); (iii) `⇐`: B1's `commonKernel_trivial_iff_closure_eq_top` gives
  `closure {β_i} = ⊤` in `Hom(H, Circle)`, and every character is then reached by `Subgroup.closure_induction_left` starting from `czero` and adding `β_i` (inverses are
  handled by `x⁻¹ = x^(ord x - 1)`, `inv_mul_of_mul`). The `cadd`/`toCircle` compatibility (`toCircle_cadd`) is what B3 listed as "NOT DONE item 1" for the addition; `csub`/`cneg` are still open (B6b).
* **`Rel` instead of a dependent function.** `symOfModel` is *defined* by choice from `exists_rel`, but nothing but `Rel` is ever used (`rel_fun` : unique; `rel_inj` :
  injective). Subgroups never need a canonical choice because `IsListOf` determines the subgroup (`listOf_subgroup_unique`) and, for sorted lists, the list
  (`listOf_list_unique`).
* **`Nodup` of `symbols`** is a separate argument (membership alone cannot show it): nested `List.nodup_flatMap` with a "key" (`H`, then `|β|`, then `β`), `nodup_msets`,
  B4's `subgroups_nodup`. ≈ 60 lines. It is needed for `card_symbols` and will be needed for `colOf` (`idxOf`) in B6b.

## MEASURED
* Each of the three files compiles in ≈ 3 s wall (≈ 1.9 s user) with the dependencies pre-built (`lean` with `LEAN_PATH` to the main checkout's build: the time is the `import Mathlib`); no heartbeat option was raised, no `maxRecDepth` issue, no `decide +kernel` over `Perm (Fin 4)`.
* Kernel counts: `S₃ (n=2)`: 11 symbols; `C₃ (n=2)`: 5 symbols (`{χ},{χ²},{χ,χ},{χ²,χ²},{χ,χ²}`; one `Y`).
* `bash scripts/ci.sh` (run once, at the end, incremental build with the three new modules): `PASS lake build (48s)`, `PASS forbidden tokens`, `PASS axioms gate (8s)` (179 declarations audited, 168 with exactly the 3 standard axioms, 11 with fewer), `PASS python suites (16s)`, `PASS layer check`, `PASS downstream project (11s)`, **`CI: ALL GATES PASSED`**.

## Dead ends / honest caveats
* `set D := E.tab.exponent` inside `generates_iff` made `simp` leave goals `toCircle E D H … = tc E H …` (defeq, not syntactic); fixed by `show`/`rw` with the explicit form.
* In the sanity lemma `symOfModel_eq_phi` the two `idx`'s (B2's `BridgeS3.idx` and B3's `CharBridge.idx s3E`) are definitionally but not syntactically equal; one `rfl`.
* `symOfModel_eq_phi` states "∃ model symbol `s` with `s.H = Hidx (hh j)` and `symOfModel hs = φ j`" (found by `decide +kernel`), not `symOfModel (the j-th element of symbols) = φ j`: the `j`-th element
  equals `encode j` only up to `BEq` (`BC.Sym` derives `BEq`, not `DecidableEq`, so `symbols_tie` is a `==` statement). All that matters, `Rel`, only uses the three fields.
* `BC.Sym` has no `DecidableEq`; `card_symbols` uses `classical` for the `Finset`.
* Nothing here talks about the *order* of the symbols (columns): `symbolsEquiv` is a bijection of types, not an order-preserving map; B5 (order independence) is separate.
* For the *development* I compiled with plain `lean` and a `LEAN_PATH` to the main checkout's build (this worktree had no `.lake`); the final `.lake` was an APFS clone for `ci.sh`.

## What B6b / B6c still need (READ, NOT DONE)
B6b (relations (C)/(V)/(B2)/`Θ₂` ↔ `relBC`) and B6c (assembly `FreeSym ⧸ relBC ≃ BCModel`) can now use `symbolsEquiv` as the identification of columns with abstract symbols.
Still missing, in the order they are needed:
1. **Column indexing.** `BCModel n E` is `PresentedGroup (#rows) (#symbols) rows`; `FreeSym G n = (Sym G n →₀ ℤ)`. Build `FreeSym G n ≃ₗ (Fin #symbols → ℤ)` from `symbolsEquiv` + `List.Nodup` (`symbols_nodup`, `List.nodup` gives `getElem`/`idxOf` inverses); `colOf syms s = syms.idxOf s` is then the position of `s`, *provided* `s ∈ syms` — which for (C)/(B2) follows from the bijection once the transported symbol is shown to be an abstract symbol (this is the general form of the per-group check `rowsInRangeOK`). B2's `fe`/`fe_single` do it for `Fin 11`.
2. **(V).** `cadd D bi bj == czero H` ↔ `b_i * b_j = 1`: `toCircle_cadd` + `toCircle_czero` + `toCircle_injective` (all here); then `i < j` positions in the sorted list ↔ two members of the multiset.
3. **(B2) without the `Θ₂` term.** `csub`, `cneg`: `toCircle (cneg a) = (toCircle a)⁻¹`, `toCircle (csub a b) = toCircle a * (toCircle b)⁻¹` (not proved; `zc_csub`/`zhom_csub` in `SideCondition.lean` are the `ZMod` versions); `setAt s.β i δ` + `sortBy lexLt` ↔ `Multiset.cons`/`erase` on the image multiset (needs `List.Perm` lemmas for `setAt`/`eraseAt`, and `sortBy_perm`, `mem_msets_iff` to put the result back in `msets`); `eraseAt` for the `bi == bj` branch (4.1).
4. **(B2) with `Θ₂`.** `kernelOf H δ` is a list of indices; prove `IsListOf E (kernelOf H δ) (ker δ)` (the filter is a subgroup list: closed under the table product, uses B3's `isHom_iff`); `restrictChr H K b` ↔ `res Ks (toCircle b)` (R7 `res`, `Set.mulIndicator`); side condition: `side_condition_iff` (C9 T3) + `mem_charSpan_iff` give "some `b_k ∈ ⟨δ⟩`" ↔ "`β|_K` has a zero entry" = `¬ ZF s K`; `Sym.restr` / `rF` of R7 do the rest.
5. **(C).** `conjSub g H = sortNat (H.map (T.conj g))` ↔ `Hs.map (MulAut.conj els[g])` (needs: `sortNat` of a nodup list is a strictly increasing permutation — an `insertBy`-sort lemma, analogous to `sortBy_perm`/`sortBy_sorted` here; `T.inv` ↔ `⁻¹`); `conjChr g H b` ↔ `b ∘ conj g⁻¹` on `toCircle`; the symbol `(gHg⁻¹, gYg⁻¹, β^g)` is again an abstract symbol (R7's `Thm52Conj.lean` has the abstract conjugation); the (C) rows are over *all* `g ∈ G` (decision D2), R7 uses the orbit relation for all `g`.
6. **Assembly (B6c).** `Submodule.map` of `relBC` under the column equivalence = `rowSpan` of `relationRows` (B2's `map_relBC_eq` is the S₃ pattern: both inclusions, `rows_cases`/`inRows_*` replaced by (2)–(5)), then `PresentedGroup`-level equivalence (`presented_congr`, `abstractEquiv` of B2).
