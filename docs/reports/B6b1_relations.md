# B6b-1 — relations (V) and (B2) *without* `Θ₂`, and (4.1): model rows ↔ abstract generators, for every `GroupEnum` (branch `claude/b6b1-vb2-48f12c`)

Labels: **PROVED** = compiles, no `sorry`, `#print axioms` = `propext, Classical.choice, Quot.sound` (printed at the end of each file / by the build).
**MEASURED** = a number I ran. **NOT DONE** = not attempted (belongs to B6b-2 / B6c). Written by Claude (AI-assisted); statements with a `REVIEW:`
docstring are for the student to read.

## Result in one paragraph
**PROVED for every finite group `G` given by `E : GroupEnum G` and every `n`** (no restriction as in B2's S₃ file): the three families of
relations (V), (4.1) and the *base part* `s − s₁ − s₂` of (B2) produced by the executable model (`GTab.relV`, `GTab.relB2`, `Model.lean`) are exactly,
under the column identification `colEquiv`, the abstract generators of R7's `relBC` (`Thm52.Rel.V`, `Rel.eq`, `Rel.b2` minus its `Θ₂` term), and
conversely every abstract generator of those three kinds is such a model row. The `Θ₂` term (`theta`, kernel `H̄`, restriction) and relation (C)
are **not** treated here (B6b-2); the statements are shaped so that B6c can add them (`mem_relB2` exposes the base row and the `Θ₂` row
`base ++ [(col s3, −1)]` separately).

Files (all in lib `SNFCertScale` through the glob `SNFCert.Roadmap.+`, registered in `SNFCert.lean`; no existing statement or definition touched):

| file | lines | content |
|---|---|---|
| `SNFCert/Roadmap/RelBridge.lean` | 190 | `LawfulBEq BC.Sym` (instance), `colFin`, `symIdx`, **`colEquiv`**, `colEquiv_single`, `rowVec` (sparse row ↦ vector), `colEquiv_row1/2/3` |
| `SNFCert/Roadmap/RelBridgeV.lean` | 274 | list lemmas (`perm_eraseAt`, `setAt_perm`, `two_pos`, `exists_two_of_multiset`, `exists_pos_two`) and **(V)**: `relV_ne_nil_iff`, `V_model_to_abs`, `V_abs_to_model` |
| `SNFCert/Roadmap/RelBridgeB2.lean` | 231 | `val_cneg`, `toCircle_cneg`, `toCircle_csub`, `isHom_csub`; abstract side `exists_B2Ctx`, `exists_eqSym`, `eqSub`, `IsChr.mul'/inv'/apply_inv` |
| `SNFCert/Roadmap/RelBridgeB2b.lean` | 449 | `b2s1/b2s2/b2s3/b2base/b2eqrow`, **`mem_relB2`**, `mem_symbols_of_fields`, `B2_core`, **`B2_model_to_abs`, `B2_abs_to_model`**, `eq_core`, **`eq_model_to_abs`, `eq_abs_to_model`** |

## 1. Column indexing (task item 1) — PROVED
```lean
def  symIdx (E : GroupEnum G) (n) : {s // s ∈ E.tab.symbols n} ≃ Fin (E.tab.symbols n).length      -- position in the list
noncomputable def colEquiv (E) (n) : FreeSym G n ≃ₗ[ℤ] (Fin (E.tab.symbols n).length → ℤ)            -- symbolsEquiv.symm, symIdx, linearEquivFunOnFinite
theorem colEquiv_single (hs : s ∈ syms) (h : Rel E n s t) (a) :
    colEquiv E n (Finsupp.single t a) = Pi.single ⟨colOf syms s, _⟩ a
```
* `colOf syms s = syms.idxOf s` is the position of `s` **iff `s ∈ syms`** (`colOf_lt`, `symIdx`); so every column index that appears is `< #syms`
  (this is the general form of the per-group check `rowsInRangeOK`, for rows built from model symbols).
* `colEquiv (single t a)` is the basis vector of the column of the model partner of `t` (`colEquiv_single`; the partner is `(symbolsEquiv).symm t`, `modelSym`).
* Sparse rows ↔ vectors: `rowVec N r := fun j => r.coeff j`; `rowVec_one/two/three` compute it for the 1-, 2- and 3-term rows
  `[(c,1)]`, `[(c,1),(c',−1)]`, `[(c,1),(c',−1),(c'',−1)]` (`colEquiv_row1/2/3` combine the two).
* **Found while doing this:** `BC.Sym` derives only `BEq`, and `colOf` uses `List.idxOf` (which needs `==`). I added `instance : LawfulBEq BC.Sym` (proved from the three fields, `beq_sym_eq`). This is a new global instance, but it is a *proof* of what the derived `BEq` obviously is; it changes no definition.

## 2. Relation (V) (task item 2) — PROVED
Model (`relV`): the row `[(col s, 1)]` iff some positions `i < j` have `cadd D (β[i]) (β[j]) == czero H`. Abstract (`Rel.V`): `t.β = b ::ₘ b' ::ₘ rest`, `b * b' = 1`, generator `single t 1`.

| model clause (`Model.lean`) | abstract clause (`Thm52Rel.lean`) | Lean |
|---|---|---|
| `s.β.getD i [] , s.β.getD j []`, `i < j < r` | two members `b, b'` of the multiset `t.β` (`t.β = b ::ₘ b' ::ₘ rest`) | `two_pos`, `exists_two_of_multiset`, `exists_pos_two` |
| `cadd D bi bj == czero H` | `tc bi * tc bj = 1` | `cadd_eq_czero_iff` (`toCircle_cadd`, `toCircle_czero`, `toCircle_injective`, `isHom_cadd`, `isHom_czero`) |
| row `[(colOf syms s, 1)]` | generator `single t 1`, `t` = partner of `s` | `colEquiv_row1` |
| `relV D syms s ≠ []` | `∃ b b' rest, t.β = b ::ₘ b' ::ₘ rest ∧ b * b' = 1` | **`relV_ne_nil_iff`** |
| every row of `relV` | `Rel.V` generator, and `colEquiv` of it is the row | **`V_model_to_abs`** |
| every `Rel.V` generator | a model symbol `s` with row `[(col s,1)] ∈ relV` | **`V_abs_to_model`** |

## 3. Relation (B2), base part, and (4.1) (task item 3) — PROVED
Character algebra: `toCircle (cneg a) = (toCircle a)⁻¹` (`toCircle_cneg`), `toCircle (csub a b) = toCircle a * (toCircle b)⁻¹` for equal lengths
(`toCircle_csub`), and `isHom_csub` (the difference of two `isHom` characters is an `isHom`; from `ZHom`/`zhom_csub` of C9 plus the new `isHom_of_zhom`).
Perm lemmas: `perm_eraseAt : l ~ l[i] :: eraseAt l i`, `setAt_perm : setAt l i v ~ v :: eraseAt l i`, and `two_pos` (positions `i < j`:
`l ~ l[i] :: l[j] :: R`, `eraseAt l j ~ l[i] :: R`, `setAt l i v ~ v :: l[j] :: R`, `setAt l j w ~ l[i] :: w :: R`).

| model clause (`relB2`) | abstract clause | Lean |
|---|---|---|
| positions `i < j` of sorted `β`, `bi = β[i]`, `bj = β[j]` | `s.β = b₁ ::ₘ b₂ ::ₘ rest` | `two_pos`, `exists_two_of_multiset` |
| `bi == bj` → row `s − (H,Y,eraseAt β j)` | `Rel.eq`: `s.β = b ::ₘ b ::ₘ rest`, `s'.β = b ::ₘ rest` (4.1) | `eq_core`, `eq_model_to_abs`, `eq_abs_to_model` |
| `δ := csub D bi bj` | `b₁ * b₂⁻¹` | `toCircle_csub` |
| `s1 := (H,Y,sortBy lexLt (setAt β i δ))` | `B2Ctx`: `s₁.β = (b₁b₂⁻¹) ::ₘ b₂ ::ₘ rest` | `B2_core` (`sortBy_perm`, `setAt_perm`/`two_pos`) |
| `s2 := (H,Y,sortBy lexLt (setAt β j (csub D bj bi)))` | `s₂.β = b₁ ::ₘ (b₂b₁⁻¹) ::ₘ rest` | `B2_core` |
| `s1`, `s2`, `s'` are columns (`∈ symbols`) | `s₁`, `s₂`, `s'` are `Sym`s (fields `isChr, ne_one, card, gen`) | `mem_symbols_of_fields`, `exists_B2Ctx`, `exists_eqSym` |
| `H̄ := H.filter (δ x == 0)` (used only in the `Θ₂` row) | `Hb`: `x ∈ Hb ↔ x ∈ H ∧ b₁ x = b₂ x` | `eqSub`, `mem_eqSub` (the subgroup exists abstractly; the model list ↔ `Hb` identification is B6b-2) |
| base row `[(col s,1),(col s1,−1),(col s2,−1)]` | `single t 1 − single t₁ 1 − single t₂ 1` (= generator `− theta`) | `colEquiv_row3`, **`B2_model_to_abs`**, **`B2_abs_to_model`** |
| which rows `relB2` contains | — | **`mem_relB2`** (exact description, incl. `base ++ [(col s3,−1)]`) |

* `B2_model_to_abs`: given a model symbol `s ↔ t` and positions `i<j` with different entries, there are `t₁ t₂ Hb b₁ b₂ rest` with `B2Ctx t t₁ t₂ b₁ b₂ rest Hb`, `s1 ↔ t₁`, `s2 ↔ t₂`, `s1 s2 ∈ symbols`, **for both `θ`**: `Thm52.Rel θ (single t 1 − single t₁ 1 − single t₂ 1 − theta θ t (b₁b₂⁻¹) Hb)`, and `colEquiv (single t 1 − single t₁ 1 − single t₂ 1) = rowVec (b2base …)`.
* `B2_abs_to_model`: given any `B2Ctx t' t₁' t₂' b₁ b₂ rest Hb`, the partner `s` of `t'` has positions `i<j` with different entries, `s1 s2 ∈ symbols`, `(s1↔t₁' ∧ s2↔t₂') ∨ (s1↔t₂' ∧ s2↔t₁')` (the abstract context allows either order of `b₁,b₂`; the base row is symmetric), and `colEquiv (t' − t₁' − t₂') = rowVec (b2base …)`.
* `eq_model_to_abs` / `eq_abs_to_model`: same for (4.1) with `b2eqrow`, valid for both `θ`.

## How B6c should combine (READ)
For a generator `x` of `relBC true`:
* `Rel.V`: `V_abs_to_model` ⇒ `colEquiv x ∈ rowSpan` (the row `[(col s,1)]` is in `relV`, hence in `relationRows` up to `dropTrivialRows`, which only normalises/dedups: `coeff` unchanged).
* `Rel.eq`: `eq_abs_to_model` + `mem_relB2` (first disjunct).
* `Rel.b2`: `B2_abs_to_model` gives `colEquiv(base)`; the `Θ₂` part (B6b-2) must show `colEquiv (theta true t δ Hb) = 0` when some `b_k ∈ ⟨δ⟩` (model: row `= base`, `mem_relB2` second disjunct) and `= e_{col s3}` otherwise (third disjunct). The `any span.contains` test is in `mem_relB2` verbatim.
Converse inclusion: `mem_relB2` splits a model row into the three cases; `eq_model_to_abs`, `B2_model_to_abs`, `V_model_to_abs` produce the abstract element (plus `Θ₂` for the third case).

## Things I noticed / honest caveats
* **Not proved here:** relation (C); the `Θ₂` term and `kernelOf`/`restrictChr` transport; the assembly `Submodule.map relBC = rowSpan relationRows`; `dropTrivialRows` (rows normalised, trivial rows dropped, duplicates removed) — a vector-level statement `coeff`-preserving is easy but is B6c's. No claim is made about `BCModel` itself yet.
* `relB2` loops over *positions* `i < j` of a list that may repeat a character; `B2_abs_to_model` therefore picks *some* positions realising `(b₁,b₂)` (`exists_pos_two`); different choices give the same pair of symbols (shown through `Sym.ext`).
* `exists_pos_two`/`two_pos` need no `DecidableEq`; `exists_two_of_multiset` uses `List.perm_cons_erase` (needs `DecidableEq Chr`, available).
* The `LawfulBEq BC.Sym` instance is global (declared in `RelBridge.lean`); if another branch declares one too, remove one.
* `theta`'s test in R7 is `∃ c ∈ s.β, ∃ m : ℤ, c = δ ^ m` whereas the model tests `s.β.any (charSpan D H [δ]).contains` with `δ = bi − bj` (for the pair `(i,j)` with `bi ≤ bj` lexicographically). Under `B2_abs_to_model` the abstract `δ = b₁b₂⁻¹` may be `δ⁻¹` of the model's; the cyclic subgroups agree, which B6b-2 needs (`mem_charSpan_iff`).

## MEASURED
* Each file compiles with `lake env lean` in a few seconds beyond `import Mathlib` (RelBridgeB2b ≈ 15 s, dominated by elaboration of `B2_core`/`B2_abs_to_model`); no `maxHeartbeats` change, no `decide`.
* `#print axioms`: all headline theorems = `propext, Classical.choice, Quot.sound`.
* `bash scripts/ci.sh` (final run): `PASS lake build (17s)` (incremental), `PASS forbidden tokens`, `PASS axioms gate`, `PASS python suites`, `PASS layer check` (no new known violation), `PASS downstream project`, **`CI: ALL GATES PASSED`**.
