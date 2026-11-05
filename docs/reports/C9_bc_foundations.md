# Report C9 — foundations of the BC model (what is now a theorem instead of code to read)

Branch `claude/wizardly-cray-hfhrlr`. Written by Claude (AI-assisted; everything is to be reviewed by the student).
No existing `REVIEW:` definition was changed. New files import only `SNFCert.Presentation` and `SNFCert.BC.{Group,Char,Model}`.

## Status
| target | status |
|---|---|
| T1 cleaning preserves the relation lattice | **done** |
| T2 declarative relations | **done** (core theorem); see below |
| T3 (B2) side condition | **done**, in general (all groups given by a `GroupEnum`) |
| T4 order independence | **not attempted**; obstacle analysed below |

## T1 — `dropTrivialRows` does not change the lattice (done)
Files: `SNFCert/PresentedLattice.lean` (imports `SNFCert.Presentation` only), `SNFCert/BC/Clean.lean`.

* `rowLattice n rows : Submodule ℤ (Fin n → ℤ)` := span of the coefficient vectors of the rows (depends on the *set* of rows only).
* `rowSpan_relMatrix : rowSpan (relMatrix rows.length n rows) = rowLattice n rows`.
* `SparseRow.coeff_normalize : r.normalize.coeff j = r.coeff j`.
* `mem_dropTrivialRows : x ∈ dropTrivialRows rows ↔ ∃ r ∈ rows, x = r.normalize ∧ r.normalize ≠ []`.
* **`rowLattice_dropTrivialRows : rowLattice n (dropTrivialRows rows) = rowLattice n rows`** for *any* `rows`.
* `PresentedGroup.equivDropTrivialRows : PresentedGroup (dropTrivialRows rows).length n (dropTrivialRows rows) ≃+ PresentedGroup rows.length n rows`.
* `GTab.rawRows T n := syms.flatMap (relC ++ relV ++ relB2)`, `relationRows_eq_dropTrivialRows : relationRows = dropTrivialRows rawRows` (`rfl`),
  and **`BCModel.equivRaw n E : BCModel n E ≃+ PresentedGroup rawRows.length #symbols rawRows`**.

Consequence: the normalisation, the removal of zero rows and of repeated rows (C2 deviation 3) are not part of the mathematical definition.
Axioms: `propext, Classical.choice, Quot.sound`.

## T2 — declarative relations, same lattice (done)
File `SNFCert/BC/Declarative.lean` (imports `SNFCert.BC.Clean` = `Presentation` + `Model` + my T1 file).

Definitions (all `REVIEW:`-marked; they quote spec §1; `FreeSym := Sym →₀ ℤ` is the free abelian group on formal symbols):
* helpers, defined once: `Sym.conj T g s` (`(gHg⁻¹, gYg⁻¹, β^g)`), `Sym.dropAt s j` (`β ∖ {b_j}`), `Sym.diff D s i j` (`b_i − b_j`),
  `Sym.setAt s i c` (`β[i := c]`), `Sym.restrict s K` (`(K,Y,β|_K)`), `kernelOf H δ` (`ker δ`).
  (`eraseAt_eq`, `setAt_eq` show that the model's `eraseAt`/`setAt` are `List.eraseIdx`/`List.set`.)
* `GTab.declC`  — `{ s − s^g | s symbol, g ∈ G }`; `GTab.declV` — `{ s | s symbol, ∃ i<j, b_i+b_j = 0 }`;
  `GTab.declB2eq` — `{ s − (s∖b_j) | ∃ i<j, b_i = b_j }`; `GTab.declB2a` — `b_i ≠ b_j`, `∃ b_k ∈ ⟨δ⟩`: `s − s₁ − s₂`;
  `GTab.declB2b` — `b_i ≠ b_j`, no `b_k ∈ ⟨δ⟩`: `s − s₁ − s₂ − (H̄,Y,β|_{H̄})` (`Θ₂`); `GTab.declRels` — the union.
  Positions are `Fin s.β.length`-quantified (`s.β.get i`), not `getD`/`range` loops.
* `genVec syms s` (the column named by the symbol `s`: 1 at `syms.idxOf s`; zero vector for a non-symbol) and
  `interp syms : FreeSym →ₗ[ℤ] (Fin #syms → ℤ)`.

Theorems:
* `mem_relB2`: membership in the loop-built `relB2` rows ⇔ the three quantified cases (the `if`s, `range`/`flatMap` and `getD`s disappear);
  `mem_rawRows`; `vec_term` (a row `(colOf s, a) :: r` has vector `interp (single s a) + vec r`).
* `GTab.decl_le_raw`, `GTab.raw_le_decl`, hence
  **`GTab.lattice_decl : (span ℤ (T.declRels n)).map (interp (T.symbols n)) = rowLattice #symbols (T.relationRows n)`** (⊆ and ⊇).
* **`BCModel.equivDecl n E : BCModel n E ≃+ (Fin #symbols → ℤ) ⧸ (span ℤ (E.tab.declRels n)).map (interp …)`**.

Axioms of `lattice_decl`, `equivDecl`: `propext, Classical.choice, Quot.sound`.

What T2 does *not* remove from the trusted reading (be honest about it):
* the **symbol list** `T.symbols n` (subgroups, centralisers, `Y`, characters, multisets, `generates`) is still code: the declarative
  relations quantify over the elements of that list; T2 says nothing about whether the list is the right set of symbols;
* the **side condition** is still `b ∈ charSpan D H [δ]` (code); T3 relates it to the paper's wording;
* a relation mentioning a non-symbol contributes its other terms (the `colOf` hole of C2/C8): in the declarative form this is the
  convention `genVec s = 0` for a non-symbol `s`. It is not excluded here;
* β is stored as a sorted list (`sortBy lexLt`), the multiset convention is inside the helpers; `genVec` uses the first occurrence in `syms`.

## T3 — the (B2) side condition, in general (done)
Files `SNFCert/BC/SideCondition.lean` (arithmetic, no group fixed) and `SNFCert/BC/SymbolFacts.lean` (the model).

**`mem_charSpan_iff`** (`SideCondition.lean`): for a table `T`, `D ≠ 0`, a duplicate-free list `H` closed under `T.mul`, and value lists
`b, δ` with `ZHom T D H b`, `ZHom T D H δ` (`ZHom.of_isHom`: `isHom` implies it; `zhom_csub`: differences of homomorphisms are homomorphisms):
`b ∈ charSpan D H [δ] ↔ ∀ x ∈ H, Chr.val H δ x = 0 → Chr.val H b x = 0`.
Proof: values are read in `ZMod D` (`zc`, `zc_cadd`, `zc_cnsmul`, `chr_ext`); the pairs `(δ(x), b(x))` form an additive subgroup `Q`
of `(ZMod D)²` (`addSubgroupOfAddClosed`: finite + closed under `+`); `zmod_graph` (subgroups of `ZMod D` are cyclic, counting `t`-torsion in a
cyclic group) gives `m` with `b(x) = m·δ(x)`; by Lagrange in the image subgroup `I` of `δ`, `(m % |I|)•δ = m•δ` and `|I| ≤ |H|`, so the `|H|`
rounds of `charSpan` suffice (`go_spec`, induction on the fuel, `charSpan_sound`, `cnsmul_mem_charSpan`). The other direction uses only that
members of `⟨δ⟩` are multiples of `δ`.

**What makes it apply to the model** (`SymbolFacts.lean`, for `E : GroupEnum G`):
* `GroupEnum.isGroupTab E : E.tab.IsGroupTab` — closed, associative, `T.one` is the identity (from `tab_spec` + group axioms; includes `T.one = idxOf 1`);
* `closure_spec` — `T.closure gens` is duplicate-free, contains `1`, closed under multiplication (the fixpoint iteration with fuel `|G|` really reaches it);
* `subgroups_spec` — every `H ∈ T.subgroups` is duplicate-free, `< |G|`, closed under multiplication (via `joinStep_good`, `cyclicReps_lt`);
* `symbol_spec` — a symbol has `s.H ∈ T.subgroups` and every `b ∈ s.β` is an `isHom` character of `s.H`; `exponent_pos`;
* **`side_condition_iff E n hs i j`**: for a symbol `s ∈ E.tab.symbols n` and positions `i, j`,
  `(∃ b ∈ s.β, b ∈ charSpan D s.H [b_i − b_j]) ↔ (∃ b ∈ s.β, β|_{ker δ}`-entry `b|_{ker δ} = 0)` (`restrictChr … = czero …`).
  This replaces the C2/C8 kernel tests (`thetaEquivOK`: S₃, and the C8 Lean runs for 14 configurations) by a proof for every group.
* `declB2aP`, `declB2bP`, `declRelsP` — the declarative relations with the paper's wording of the side condition ("`β|_{H̄}` has a / no zero entry");
  **`declRelsP_eq : E.tab.declRelsP n = E.tab.declRels n`** and **`BCModel.equivDeclP`**: `BCModel n E ≃+ ℤ^{#symbols} ⧸ image of span (declRelsP)`.

Axioms of all of the above: `propext, Classical.choice, Quot.sound`. No `sorry`/`native_decide`.

Still *not* proved (T3 adjacent): completeness of `T.subgroups` (every subgroup is found) and of `T.chars` (every homomorphism `H → ℤ/D` is found).
The proofs above show the *found* subgroups are subgroups and the *found* characters are characters.

## T4 — independence of the `GroupEnum` order: not attempted; what the obstacle is
Statement wanted: for two enumerations `E, E'` of the same `G`, `Nonempty (BCModel n E ≃+ BCModel n E')`.
The natural proof builds `σ i := E'.els.idxOf (E.els[i])` (a bijection `[0,|G|) → [0,|G|)`, well defined by `complete`/`nodup`) and maps
a symbol `(H,Y,β)` of `E` to `(sort σH, sort σY, sort (β ∘ reindex))`, then shows the induced bijection of generators carries the relation lattice of
`E` onto that of `E'`. Where it breaks, in the order I would hit it:
1. **Completeness of the enumerations (the real blocker).** The map sends the *found* symbols of `E` to symbols of `E'`, but it is onto the
   *found* symbols of `E'` only if both runs find *all* subgroups (`T.subgroups`) and *all* characters (`T.chars`). Neither completeness is proved
   (C7 items 2–3; T3 above only proves that what is found is a subgroup/character). Without it the two symbol lists could in principle differ in size.
   Proving completeness of `subgroups` needs: every subgroup is a join of cyclic subgroups + the `joinStep` fixpoint argument; for `chars`: every hom `H → ℤ/D`
   is determined by its values on `greedyGens` and those values satisfy `ord(g)·v ≡ 0`, plus `extendVals` reaching every element.
2. **Relabelling lemmas.** Every helper (`conjSub`, `conjChr`, `restrictChr`, `csub`, the `Y`/centraliser filters, `sortNat`, `sortBy lexLt`) has to be shown natural
   in `σ`. The two sorts are the delicate part: `sortBy lexLt` on characters is only a canonical form if `lexLt` is a strict total order (not yet proved), and a
   character of `H` is a value list *in the order of the sorted index list of `H`*, which `σ` permutes — so the character tables are re-indexed by the
   permutation that sorts `σH`.
3. **Bookkeeping**, not hard: the bijection of generators is a column permutation, so by `rowLattice` (T1) it suffices to compare lattices up to this permutation;
   T2's declarative form helps, because (C), (V), (B2) are then visibly stated in terms of operations that commute with relabelling.
Empirical evidence (C8 attack (a)): S₃, C₂×S₃, S₄ with scrambled orders give the same symbol set, cokernel and HNF up to relabelling.
Estimated effort for a full proof: more than a day (mostly item 1).

## What changed in existing files
* `SNFCert.lean`: five import lines added (`PresentedLattice`, `BC.Clean`, `BC.Declarative`, `BC.SideCondition`, `BC.SymbolFacts`); `SNFCert/Axioms.lean`: the matching imports and `#print axioms` lines.
* Nothing in `SNFCert/BC/{Group,Char,Model}.lean`, `Presentation.lean`, `Checker.lean`, `Sparse/` was edited. No `REVIEW:` definition changed meaning, no existing statement changed.
* New `REVIEW:`-marked definitions (for the student to read against spec §1): `Sym.conj/dropAt/diff/setAt/restrict`, `kernelOf`, `GTab.declC/declV/declB2eq/declB2a/declB2b/declRels`,
  `GTab.declB2aP/declB2bP/declRelsP`. (Plus the non-`REVIEW` support: `genVec`, `interp`, `rowLattice`, `GTab.rawRows`, `ZHom`.)

## Honest list of what is still trusted / unproved after C9
1. The **symbol list** `T.symbols n` (and with it `subgroups`, `ysOf`, `chars`, `msets`, `generates`) is still code. C9 proves what the found subgroups/characters satisfy
   (`subgroups_spec`, `symbol_spec`), not that the list is complete or that `ysOf`/`generates` implement "H ≤ Y ≤ Z_G(H)" / "β generates H^∨".
2. **`colOf` hole** (C2 deviation 6): a relation that mentions a non-symbol silently loses that term. In the declarative form this is the convention `genVec s = 0` for a
   non-symbol `s` (`interp_single`); it is not excluded. (`rowsInRangeOK` / `chunks_inRange` remain the checks, for the specific groups.)
   Likewise `genVec` is the *first* occurrence of `s` in `syms`; `syms` having no repetition is not proved (the oracle comparison covers it for the tested groups).
3. β is stored as a **sorted list** (`sortBy lexLt`); that this is a faithful representation of multisets (totality/antisymmetry of `lexLt`) is not proved.
4. Independence of the enumeration order (T4), and the link spec = paper (the student's review) — unchanged.
5. The new `REVIEW:` definitions are themselves statements to be read; they are shorter and quantified, but they are not "obviously" the paper's — the C8 list in §8 still applies.

## Verification performed
* Each new file: `lake env lean` clean (no errors; a few lint warnings about deprecated `if_pos`/`if_neg` and unused simp arguments remain), `#print axioms` of
  `rowLattice_dropTrivialRows`, `BCModel.equivRaw`, `GTab.lattice_decl`, `BCModel.equivDecl`, `mem_charSpan_iff`, `side_condition_iff`, `subgroups_spec`, `BCModel.equivDeclP`
  = `[propext, Classical.choice, Quot.sound]`; `grep` finds no `sorry`/`native_decide`/`axiom` in the new files.
* Full `lake build` on the final tree (`7de7086` plus report-only commits): `SNFCert.Instances`, `SNFCert.InstancesC2S3`, `SNFCert.BC.Stage.S4` built one at a time, then `lake build` of everything: all four **Build completed successfully, exit 0** (about 2.5 + 4 + 4.5 + 2 min on this container, container clock 23:05–23:18).

## Log (container clock; wall-clock for the whole session was not measured separately)
* Step 0 bootstrap OK. `5cdbf91` T1 (22:39), `86e438c` T2 (22:48), `194c399` T3 part 1 (22:58), `7de7086` T3 complete (23:05). The commit stamps are only
  the times of the commits; the work before each includes several compile/fix rounds (typical fix loops: simp lemma names, `Fin`/`ℕ` index conversions, `ZMod` casts).
* Dead ends: none that were abandoned. The first attempt at the `relB2` membership lemma rewrote `getD` inside `simp` and lost the `Fin` form; fixed by
  rewriting `hc1/hc2 : getD = get` before `simp`. For T3 I first considered a purely list-level proof; going through `ZMod D` and cyclic-group counting was shorter.
