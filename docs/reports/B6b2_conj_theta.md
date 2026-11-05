# B6b-2 — relation (C) and the `Θ₂` term of (B2): model rows = R7's generators (branch `claude/b6b2-c-theta-ff48ce`)

Labels: **PROVED** = the file compiles, no `sorry`, `#print axioms` = `propext, Classical.choice, Quot.sound` (printed at the end of each file).
**MEASURED** = a number I ran. **READ** = checked by reading only. **NOT DONE** = not attempted.
Written by Claude (AI-assisted); definitions/statements with a `REVIEW:` docstring are for the student to read.

## Result in one paragraph
**PROVED, for every `E : GroupEnum G` and every `n` (no restriction on `G`):**
(a) the model's relation (C) row `s − s'` with `s' = (conjSub g H, conjSub g Y, sortBy lexLt (β.map (conjChr g H)))` is, under `symbolsEquiv`,
exactly R7's generator `t − t^γ` (`Thm52.Sym.conj`) with `g = idx γ`; as a statement about *sets of relations*: `relC_gens_eq`.
(b) the `Θ₂` contribution of a (B2) row — "nothing if some `b_k ∈ ⟨δ⟩`, otherwise `−(H̄, Y, β|_H̄)`" — equals R7's `theta true t d (ker δ)`
under `symbolsEquiv` (`theta_row_eq`), where `H̄ = H.filter (val δ == 0)` *is* the subgroup `ker δ` (`isListOf_kernel`), the restriction of value lists is
`Set.mulIndicator` (`tc_restrictChr`), and the model's test "`s.β.any (charSpan D H [δ]).contains`" is both `¬ ZF t (ker δ)` (`side_iff_not_zf`) and
R7's `∃ c ∈ t.β, ∃ m : ℤ, c = d ^ m` (`side_iff_theta`).
Everything is stated for **one** relation generator at the symbol level and mentions **no column index** and **no position `i < j`**: that is B6b-1's
(V)/(B2) and B6c's assembly. `δ` is an arbitrary `isHom` list (for `δ = csub bi bj` its `d = tc δ` is `b₁ * b₂⁻¹`, which is B6b-1's `toCircle_csub`).

Files (lib `SNFCertScale` through the glob `SNFCert.Roadmap.+`, registered in `SNFCert.lean`): `SNFCert/Roadmap/RelBridgeBase.lean` (199 lines),
`RelBridgeC.lean` (186), `RelBridgeTheta.lean` (339). No existing definition or statement was touched.

## What was proved
| item | Lean name | status |
|---|---|---|
| `sortNat` of a duplicate-free list is a strictly increasing permutation (analogue of `sortBy_perm`/`sortBy_sorted` for `<` on `ℕ`) | `pairwise_insertBy_nat`, `sortNat_sorted`, `sortNat_perm`, `sortNat_pairwise_lt`, `sortNat_nodup` | PROVED |
| `T.inv (idx γ) = idx γ⁻¹`; `T.conj (idx γ) (idx x) = idx (γ x γ⁻¹)` | `inv_idx`, `conj_idx`, `conj_els` | PROVED |
| a value list whose `toCircle` is a character is `isHom` (converse of B3's `toCircle_isChr`) | `isHom_of_tc` | PROVED |
| **transport**: `(H', Y', sortBy lexLt l)` is a model symbol and `Rel`-corresponds to `t'` as soon as `H' Y'` list `t'.H t'.Y` (strictly increasing), `l ⊆ T.chars H'` and `{toCircle χ} = t'.β` | `transport` | PROVED |
| **(C)** `conjSub (idx γ) H` is the sorted list of `γ Hs γ⁻¹` (`cSub γ Hs`) | `isListOf_conjSub`, `conjSub_sorted` | PROVED |
| **(C)** `toCircle (conjChr (idx γ) H b) = cF γ (toCircle b)`, and `conjChr` of an `isHom` list is `isHom` | `tc_conjChr`, `isHom_conjChr` | PROVED |
| **(C)** conjugate model symbol is a model symbol and `↔ t.conj γ` | `relC_bridge`, `conj_mem` | PROVED |
| **(C)** model (C)-rows through `symbolsEquiv` = R7's generating set of `relC` | `relC_gens_eq` | PROVED |
| **Θ₂** `H̄` = index list of `kerChr = {x ∈ t.H ∣ d x = 1}` | `kerSub`, `kerChr`, `isListOf_kernel`, `mem_kerChr_of_eq` | PROVED |
| **Θ₂** `toCircle K (restrictChr H K b) = res Ks (toCircle H b)`; restriction of `isHom` is `isHom`; restricted char trivial ⇔ `res = 1` | `tc_restrictChr`, `isHom_restrictChr`, `restrictChr_eq_czero_iff` | PROVED |
| **Θ₂** side condition: model test ⇔ `¬ ZF t (ker δ)` ⇔ `∃ c ∈ t.β, ∃ m : ℤ, c = d ^ m` | `side_iff_restrict`, `side_iff_not_zf`, `side_iff_theta`, `tc_cnsmul` | PROVED |
| **Θ₂** if no `b_k ∈ ⟨δ⟩`: `s₃` is a model symbol and `↔ t.restr (ker δ)` | `restrictSym`, `restrictSym_bridge`, `zf_of_no` | PROVED |
| **Θ₂** the whole contribution: `theta true t d (ker δ) = if any then 0 else single (symbolsEquiv s₃) 1` | `theta_row_eq` | PROVED |

## Model clause ↔ abstract clause (the part for the student to read)
| model (`Model.lean`, `Char.lean`, `Group.lean`) | abstract (R7) | where |
|---|---|---|
| `T.elems.map fun g => …` rows (C), `g` over **all** indices (D2) | `relC = span {t − t.conj γ ∣ γ ∈ G, t}` | `relC_gens_eq` (every `g ∈ elems` is `idx γ`, `exists_idx_of_mem_elems`; every `γ` gives `idx γ ∈ elems`, `idx_mem_elems`) |
| `T.inv i` = first `j` with `i·j = 1` | `γ⁻¹` | `inv_idx` |
| `T.conj g x = (g·x)·g⁻¹` | `γ x γ⁻¹` | `conj_idx` |
| `conjSub g H = sortNat (H.map (T.conj g))` | `cSub γ Hs = {x ∣ γ⁻¹ x γ ∈ Hs}` | `isListOf_conjSub` (injectivity of `conj` on indices ⇒ `Nodup`; `sortNat` strictly increasing) |
| `conjChr g H b = (conjSub g H).map (fun h' => b(g⁻¹ h' g))` | `cF γ b x = b (γ⁻¹ x γ)` | `tc_conjChr` (`val_map` + `inv_idx` + `conj_idx`) |
| `β^g := sortBy lexLt (β.map (conjChr g H))` | `t.β.map (cF γ)` as a multiset | `relC_bridge` (via `transport`: sorting is a permutation, `sortBy_perm`) |
| `kernelOf`-style `H̄ = H.filter (val H δ == 0)` | `Hb` with `x ∈ Hb ↔ x ∈ s.H ∧ b₁ x = b₂ x` (`B2Ctx.hHb`) | `isListOf_kernel`, `mem_kerChr_of_eq`; `filter_eq_kernelOf` = Declarative's `kernelOf` |
| `restrictChr H K b = K.map (val H b)` | `res Ks b = Set.mulIndicator Ks b` | `tc_restrictChr` |
| `s.β.any (charSpan D H [δ]).contains` (row is `base`) | `∃ c ∈ s.β, ∃ m : ℤ, c = δ ^ m` (⇒ `theta = 0`) | `side_iff_theta` (⇒: `charSpan_sound` + `tc_cnsmul`; ⇐: `mem_charSpan_iff`, `restrictChr_eq_czero_iff`) |
| … equivalently "`β|_H̄` has a zero entry" | `¬ ZF s Hb` (⇒ `rF s Hb = 0`) | `side_iff_not_zf` (the general-`δ` form of C9's `side_condition_iff`, which is stated for `s.diff i j`) |
| row `base − (H̄, Y, β|_H̄)` otherwise | `rF s Hb = single (s.restr Hb _ _) 1` | `restrictSym_bridge`, `theta_row_eq` |

## Proof route and what was non-obvious
* **One transport lemma instead of re-checking `GTab.symbols` conditions.** To show that the new model symbol `(gHg⁻¹, gYg⁻¹, β^g)` (resp.
  `(H̄, Y, β|_H̄)`) is in `E.tab.symbols n` one would have to redo `H ∈ subgroups`, `Y ∈ ysOf H`, `β ∈ msets …`, `generates`. Instead `transport`
  takes the *abstract* symbol (whose fields `Sym.gen`, `ne_one`, … are already proved — R7's `Sym.conj`, `Sym.restr`), gets the model symbol `s''` from B6a's
  `exists_model`, and shows `s'' = (H', Y', sortBy lexLt l)` by uniqueness of strictly increasing lists (`listOf_list_unique`) and of sorted
  lists with the same `toCircle`-multiset (`chrOf` left inverse + `List.Perm.eq_of_pairwise`). All that is then needed about the explicit formula is: the
  two lists are sorted, the characters are `isHom` (so in `T.chars`), and their images are the right multiset.
* **`isHom_of_tc`.** The only non-trivial thing about `conjChr`/`restrictChr` is that they are again model characters (`isHom`). Rather than redo the
  table-level hom computation, the converse of B3's soundness is used: length + entries `< D` + `IsChr` of the `toCircle` image ⇒ `isHom`
  (compare `ζ^a = ζ^b ⇒ a % D = b % D`). `IsChr` of `cF γ b` and of `res Ks b` are R7/Mathlib facts.
* **Side condition.** The group-theoretic content ("`β_k ∈ ⟨δ⟩` iff `β_k` vanishes on `ker δ`") is C9's `mem_charSpan_iff`, proved at the `ZMod D` level; here only
  the translation (`restrictChr = czero ↔ res = 1`, B3 injectivity) is new. For the *integer-power* form used by R7's `theta` only `⇒` needs the
  explicit shape of `⟨δ⟩` (`charSpan_sound`: members are `cnsmul j δ`, `toCircle (cnsmul j δ) = d ^ j`); `⇐` goes through `¬ ZF`.
* **`Decidable`.** R7 uses `open scoped Classical`; `theta_row_eq` needs a `classical` in the proof so that the `if` of `theta` matches.

## MEASURED
* `RelBridgeBase.lean`, `RelBridgeC.lean`, `RelBridgeTheta.lean` each compile in ≈ 4 s wall (dependencies pre-built); no heartbeat option was raised, no `maxRecDepth`, no `decide`/`native_decide`.
* `bash scripts/ci.sh` (once, after the final commit of the Lean files): `PASS lake build (34s)`, `PASS forbidden tokens`, `PASS axioms gate (7s)` (194 declarations audited, 183 with exactly the 3 standard axioms, 11 with fewer), `PASS python suites (16s)`, `PASS layer check`, `PASS downstream project (33s)`, **`CI: ALL GATES PASSED`**.

## Dead ends / honest caveats
* `omit [DecidableEq G] in` on `kerSub` is impossible (it uses `SymBridge.isChr_one`, which carries the instance). Cosmetic.
* The dictionary compares `T.inv` through `List.find?`; `inv_idx` needs existence of an inverse among `elems` (`idx γ⁻¹`) — it does not use `IsGroupTab`.
* The model's `Hbar` in `relB2` is `filter (… == 0)`, Declarative's `kernelOf` is `filter (decide (… = 0))`; `filter_eq_kernelOf` (simp `beq_eq_decide`) identifies them. `restrictSym` is literally the `s3` of `relB2`; `restrictSym_eq_restrict` ties it to `Sym.restrict` of `Declarative.lean`.
* `symbolsEquiv` is applied to a symbol *together with* its membership proof; `theta_row_eq` therefore has a `dite` (the `s₃` membership is only available in the branch "no `b_k ∈ ⟨δ⟩`").
* I did **not** test the lemmas on a concrete group beyond what the general proofs give (no `decide +kernel` sanity for S₃: B6b-1/B6c can instantiate `relC_gens_eq`, `theta_row_eq` on `s3E` and compare with B2's `map_relBC_eq`).

## What B6c still needs (READ, NOT DONE)
1. From B6b-1: column indexing (`colOf` is `idxOf` in `symbols`; `symbols_nodup` ⇒ `FreeSym ≃ₗ (Fin #symbols → ℤ)`), (V) and (B2) *without* `Θ₂` (positions `i < j` ↔ `b ::ₘ b' ::ₘ rest`, `toCircle_csub`).
   In particular the hypothesis `tc E s.H δ = b₁ * b₂⁻¹` of `mem_kerChr_of_eq` and the `isHom` of `δ = csub bi bj`.
2. Assembly: `Submodule.map` of `relBC true` under the column equivalence = `rowSpan (relationRows …)`. With the present files, the set of generators of the (C) part is `relC_gens_eq` (an equality of sets, so `Submodule.span_eq` closes it), and the `Θ₂` summand of each (B2) generator is `theta_row_eq`.
3. `relationRows` drops identically-zero rows (`dropTrivialRows`) and normalises rows (merges repeated columns): irrelevant for the span but must be handled by the assembly (as in B2's `rows_cases`).
