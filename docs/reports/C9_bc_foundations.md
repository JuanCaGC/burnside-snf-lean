# Report C9 — foundations of the BC model (what is now a theorem instead of code to read)

Branch `claude/wizardly-cray-hfhrlr`. Written by Claude (AI-assisted; everything is to be reviewed by the student).
No existing `REVIEW:` definition was changed. New files import only `SNFCert.Presentation` and `SNFCert.BC.{Group,Char,Model}`.

## Status
| target | status |
|---|---|
| T1 cleaning preserves the relation lattice | **done** |
| T2 declarative relations | **done** (core theorem); see below |
| T3 (B2) side condition | **done**, in general (all groups given by a `GroupEnum`) |
| T4 order independence | not started |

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
