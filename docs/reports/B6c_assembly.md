# B6c — assembly of the general bridge `BC_n(G)` (paper, R7) `≃` `BCModel n E` (branch `claude/b6c-assembly-0a804d`)

Labels: **PROVED** = compiles, no `sorry`, `#print axioms` = `propext, Classical.choice, Quot.sound` (printed at the end of each file and by the build).
**MEASURED** = a number I ran. **NOT DONE** = not attempted / not covered. Written by Claude (AI-assisted); statements with a `REVIEW:` docstring are for the student to read.

## Result in one paragraph
**PROVED, for every finite group `G` given by `E : GroupEnum G` and every `n : ℕ`:** R7's abstract group `BC_n(G) = FreeSym G n ⧸ relBC true` (symbols `(H,Y,β)` with `H` a Mathlib
subgroup and `β` a multiset of Circle-valued characters; relations (C), (V), (4.1), (4.2) with `Θ₂`) is isomorphic to the executable model `BCModel n E`
(the cokernel of the relation matrix of `E.tab.relationRows n`), and the isomorphism is the obvious one (abstract symbol ↦ basis vector at the position of its model partner).
Together with R7's `theorem52` the model is also isomorphic to `BC′_n(G) = FreeSym G n ⧸ relBC false`. Consequences, all PROVED: any certified isomorphism
`BCModel n E ≃+ T` (e.g. from a Smith-normal-form certificate) transfers to the abstract `BC_n(G)` and `BC′_n(G)`; any two enumerations `E, E'` of the same Lean group give isomorphic
models (this is the "order independence" B5 as an *abstract isomorphism*, see "What is NOT covered").
No `sorry`, no `native_decide`, no new axiom, no `maxHeartbeats`/`maxRecDepth` change, no `decide` in the general part (only the S₃ sanity uses `decide +kernel`).

## The full chain, link by link (student-readable)
```
BCModel n E  =  ℤ^{#symbols} / ⟨ rows of relationRows ⟩                (Model.lean: PresentedGroup m n rows  =  Coker (relMatrix m n rows))
   │  (0) relationRows = dropTrivialRows (rawRows)                      rfl; dropTrivialRows keeps the lattice          [PresentedLattice.lean, C9/T1]
   │  (1) rowSpan (relMatrix …) = rowLattice N rawRows                  rowSpan_relMatrix_dropTrivialRows                [C9]
   │  (2) rowLattice N rawRows = map colEquiv (relBC true)              map_relBC_eq_rowLattice   ← THIS TASK (B6c)
   │        ⊆ : each generator of relBC true is a model row             rel_gen_mem, conj_gen_mem
   │        ⊇ : each model row is a generator                           row_mem_map
   │  (3) colEquiv : FreeSym G n ≃ₗ ℤ^{#symbols}                        abstract symbol ↦ position of its model partner   [B6b-1 RelBridge]
   │  (4) symbolsEquiv : {s // s ∈ symbols} ≃ Sym G n                   model symbols = paper's symbols                    [B6a SymBridge2]
   │        (subgroups complete [B4], characters complete [B3 + B1 Pontryagin], generation test = Sym.gen [B6a], nodup [B6a])
FreeSym G n ⧸ relBC true  =  BC_n(G)  of R7                              (Thm52Rel/Thm52Conj: Rel, relCore, relC, relBC)
   │  (5) theorem52 (R7, Möbius inversion)
FreeSym G n ⧸ relBC false =  BC′_n(G)
```
`abstractEquivGeneral E n := Submodule.Quotient.equiv _ _ (colEquiv E n) map_relBC_eq_rowSpan` (file `BridgeGeneral.lean`), where `map_relBC_eq_rowSpan` is (2) + (0) + (1).

### How each family of relations is matched (the part for the student to read)
| paper / R7 generator (`relBC true`) | model rows (`rawRows`) | ⊆ uses | ⊇ uses |
|---|---|---|---|
| (C) `single t − single (t.conj γ)`, all `γ ∈ G`, all `t` | `relC`: `[(col s,1),(col s',−1)]`, `s' = Sym.conj T g s`, `g ∈ T.elems` | `exists_model`, `relC_bridge`, `idx_mem_elems`, `colEquiv_row2` | `exists_rel`, `exists_idx_of_mem_elems`, `relC_bridge`, `relC_mem` |
| (V) `single t` with `t.β = b ::ₘ b' ::ₘ rest`, `b·b' = 1` | `relV`: `[(col s,1)]` | `V_abs_to_model` | `V_model_to_abs` |
| (4.1) `Rel.eq`: `single t − single t'`, `t.β = b::b::rest`, `t'.β = b::rest` | `relB2`, `bi == bj`: `b2eqrow` | `eq_abs_to_model` + `mem_relB2` (1st disjunct) | `eq_model_to_abs` |
| (4.2) `Rel.b2`: `single t − single t₁ − single t₂ − theta true t (b₁b₂⁻¹) Hb` | `relB2`, `bi ≠ bj`: `b2base`, resp. `b2base ++ [(col s₃, −1)]` | `B2_abs_to_model_ord` (new), `theta_b2_pos/neg` (new), `mem_relB2` | `B2_core`, `theta_b2_pos/neg`, `mem_relB2` |

The `Θ₂` case split. R7: `theta true t d Hb = if ∃ c ∈ t.β, ∃ m : ℤ, c = d^m then 0 else rF t Hb`. Model: row `base` if `s.β.any (charSpan D H [δ]).contains`, else `base ++ [(col s₃,−1)]`.
* `any = true` ⇒ `theta = 0` (`theta_b2_pos`): the base row is the whole generator. `any = false` ⇒ `theta = single (partner of s₃) 1` and `s₃ = b2s3` is a model symbol (`theta_b2_neg`, via B6b-2's `theta_row_eq`, `restrictSym_bridge`).
* The δ vs δ⁻¹ caveat of B6b-1: the abstract `b₁, b₂` of an instance `B2Ctx` are `tc β[i], tc β[j]` *or the swapped pair*. `theta_inv_eq : theta true t d⁻¹ Hb = theta true t d Hb` (the condition `∃ m : ℤ, c = d^m` is symmetric under `m ↦ −m`) and `Hb = ker δ` in both orders
  (`theta_b2_kernel`, via `mem_kerChr_of_eq`) handle it. This is what required the new lemma below.

## What was proved (new files; all in lib `SNFCertScale` through the glob `SNFCert.Roadmap.+`, registered in `SNFCert.lean`)
| file | lines | content |
|---|---|---|
| `SNFCert/Roadmap/RelBridgeOrd.lean` | ≈ 230 | `rowVec_append`, `rowVec_neg_single`; **`B2_abs_to_model_ord`**; `theta_inv_eq`, `theta_b2_kernel`, **`theta_b2_pos`**, **`theta_b2_neg`** |
| `SNFCert/Roadmap/RelBridgeAssembly.lean` | ≈ 230 | `rawRows`, `relationRows_eq_drop`, `mem_rawRows`; `colEquiv_b2_pos/neg`; `rel_gen_mem`, `conj_gen_mem`, `map_relBC_le`; `row_mem_map`, `lattice_le_map`; **`map_relBC_eq_rowLattice`**, **`map_relBC_eq_rowSpan`** |
| `SNFCert/Roadmap/BridgeGeneral.lean` | ≈ 150 | **`abstractEquivGeneral`**, **`bridge_general`**, **`bridge_general_prime`**, `abstract_of_model`, `abstract_prime_of_model`, order-independence corollary, S₃ sanity |

* **Missing lemma added (with a different name; the B6b statement is untouched):** B6b-1's `B2_abs_to_model` does not say which position holds `b₁` and which `b₂` (it only says that `s1, s2` are `t₁', t₂'` in some order). The `Θ₂` term needs
  `δ = bi − bj` against `b₁ * b₂⁻¹`. `B2_abs_to_model_ord` is B6b-1's proof copied with one more conjunct (`(tc bi = b₁ ∧ tc bj = b₂) ∨ (tc bi = b₂ ∧ tc bj = b₁)`). No B6b proof or statement was changed.
* **`dropTrivialRows`:** not an obstacle: C9 already proved `rowLattice_dropTrivialRows` / `rowSpan_relMatrix_dropTrivialRows` (normalise, drop zero rows, dedup do not change the lattice). I assemble against the *raw* rows
  (`rawRows`, the `flatMap` inside `relationRows`) and finish with that lemma. So the (tedious) multiset/dedup bookkeeping of "exact rows" is avoided.
* **`Rel.b2` base vs `Θ₂` matching:** no obstacle once the ordering lemma exists; see the table above.

## Sanity on `S₃`, `n = 2` (task item 3) — PROVED / MEASURED
* `bridge_general_S3`: the general theorem at `s3E, 2` has literally the statement of B2's `bridge_S3`.
* `BC2_S3_abstract_general`, `BCprime2_S3_abstract_general`: `BC₂(S₃) ≅ ℤ/2` and `BC′₂(S₃) ≅ ℤ/2` for the abstract groups, now from the **general** bridge + the existing certificate `BC.BC2_S3` (no S₃-specific assembly). They re-derive B2's `BC2_S3_abstract` / `BCprime2_S3_abstract`.
* `S3_sizes`: 11 columns and 26 rows (same as B2's `Fin 11` / `Fin 26`).
* **`colEquiv_phi`**: for each `j : Fin 11`, the general `colEquiv` sends B2's hand-built abstract symbol `φ j` to the basis vector `e_j`, i.e. exactly what B2's `fe` does. So the two dictionaries (general: position in `symbols`; B2: `ψ = φeq.symm`) coincide on the 11 symbols (`decide +kernel` of `colOf_encode`, the B6a lemmas `exists_encode`, `rel_phi`).

## What the final theorem does NOT cover (precise)
1. **Faithfulness of `GroupEnum`/the table to the *intended* group.** `E.tab` is computed from the Lean group (`idxOf (a * b)` over `E.els`), so for a `GroupEnum G` the table *is* the table of the Lean type `G` — nothing to check.
   What remains is whether the Lean type is the intended group (e.g. that `Equiv.Perm (Fin 3)` is `S₃`: trivially yes; for groups imported from an external file via `#bc_auto`/`GroupFile`, that the file describes the group one has in mind is *not* covered; the theorem is about the Lean `G` only).
2. **Order independence (B5)** was not attempted as such. It is, however, a *corollary* of the general bridge as an abstract isomorphism: for two enumerations `E, E'` of the same `G`, `BCModel n E ≃+ BCModel n E'` (`BCModel_enum_independent`). What this does **not** say: that the particular
   matrix/Smith form (e.g. rows order, the exported certificate) is independent — it is the *group* that is. And it holds for `GroupEnum`s of the same Lean type `G` (different bijections of the elements to indices), not between non-isomorphic presentations of "the same group" as different types.
3. **`n = 0`:** the theorem is stated and proved for all `n : ℕ`; for `n = 0` both sides are the trivial group (both symbol sets are empty, B6a). The spec (`docs/spec/bc_definition.md`) covers `n ≥ 1` only; `bridge_general` at `n = 0` is therefore true but is not a statement about the paper.
4. **`theorem52` remains an R7 statement:** `bridge_general_prime` composes with it; whether R7's `Sym`, `Rel`, `relBC`, `theta` (the Lean formalisation of the paper's §4–§5) read the paper correctly is *R7's* review obligation (`REVIEW:` docstrings in `Thm52Sym/Rel/Conj.lean`), not discharged here.
5. **`Fintype (Subgroup G)`** is needed by `theorem52` (R7); for `E : GroupEnum G` it is derived from `Finite G` (`finite_of_enum`), noncomputably — no issue for the statements, which do not mention the instance.
6. This is a statement about the **executable model's relation lattice**. The *exported* certificates (`Data/*.lean`) are tied to the model by the existing per-group checks (`S3bc_A`, `*_group`), not by this file.
7. The model's `D = E.tab.exponent`: B3's `toCircle` interprets values as `ζ_D^v` with `D = exponent`; this is part of the dictionary B3/B6a (proved to be faithful for arbitrary `D ≥ 1` with `|H| ∣ D`-type facts), unchanged.

## MEASURED
* Each new file compiles with `lake env lean` in a few seconds beyond its dependencies (no heartbeat option raised); see `bash scripts/ci.sh` below.
* `bash scripts/ci.sh` (run twice: after the assembly, and after adding `BCModel_enum_independent` + docs): `PASS lake build` (28 s, 12 s incremental), `PASS forbidden tokens`, `PASS axioms gate` (7 s), `PASS python suites`, `PASS layer check`, `PASS downstream project`, **`CI: ALL GATES PASSED`**.
* `#print axioms` of `map_relBC_eq_rowLattice`, `map_relBC_eq_rowSpan`, `abstractEquivGeneral`, `bridge_general`, `bridge_general_prime`, `abstract_of_model`, `abstract_prime_of_model`, `BCModel_enum_independent`, `bridge_general_S3`, `BC2_S3_abstract_general`, `colEquiv_phi`: all exactly `propext, Classical.choice, Quot.sound`.

## Dead ends / caveats (honest)
* First attempt at the `b2` generator went through B6b-1's `B2_abs_to_model` directly and got stuck at exactly the ordering problem above; the fix was copying the proof with one more conjunct rather than reproving (it is ≈ 90 lines duplicated).
* `rowVec N r` (B6b-1) and `SparseRow.vec N r` (C9) are the same function under two names; `exact` unifies them by unfolding, no bridge lemma needed.
* Deprecation warnings (`dif_pos`, `dif_neg`) are left as in the neighbouring files.
