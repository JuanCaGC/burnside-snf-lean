# R7 — Theorem 5.2 in Lean: symbols, Ψ/Φ, relation compatibility (L3–L9 of the R4 roadmap)

Branch `claude/r7-thm52-lean-4b6c84`. Written by Claude (AI-assisted; the student must be able to explain every
definition and statement below). Labels: **PROVED** (Lean build green, `#print axioms` standard), **COMPUTED**,
**READ**, **DERIVED** (my own reasoning, not machine-checked), **CONJECTURE**.

> This section (§1) was written **before** the proofs, as the brief requires, so that the student can review the
> *statements* first. §2 onward is filled in as the work progresses; if a statement turned out wrong or had to change,
> §4 says so.

## 1. Statements decided up front (REVIEW these)

### 1.1 Design decision: characters are functions `G → Circle`, extended by `1`

R4 feared "dependent-type bookkeeping" for `β : Multiset (Ch H)` (the type depends on `H`). I avoid it entirely:
a character of `H ≤ G` is a function `b : G → Circle` with `b = 1` off `H` and `b(xy) = b(x)b(y)` on `H`
(`IsChr H b`). Then

* restriction to `K` is `Set.mulIndicator K b` (`res K b`), a **function `G → Circle` again**;
* equality of symbols `(H, Y, β) = (H′, Y′, β′)` is ordinary extensionality: `H = H′`, `Y = Y′`, `β = β′` (as multisets of functions) — no `cast`, no `HEq`;
* the character group is written multiplicatively (pointwise product); the paper's `b₁ − b₂` is `b₁ * b₂⁻¹`; "zero" is the constant `1`.

### 1.2 Definitions (all `REVIEW:` in the Lean docstrings)

```lean
def IsChr (H : Subgroup G) (b : G → Circle) : Prop :=
  (∀ g, g ∉ H → b g = 1) ∧ ∀ x ∈ H, ∀ y ∈ H, b (x * y) = b x * b y
def res (K : Subgroup G) (b : G → Circle) : G → Circle := Set.mulIndicator (K : Set G) b

structure Sym (G) [Group G] (n : ℕ) where           -- (H, Y, β) of SC_n(G), paper §4
  H Y : Subgroup G
  hHY : H ≤ Y
  hY  : Y ≤ Subgroup.centralizer (H : Set G)        -- H ≤ Y ≤ Z_G(H)  (so H is abelian)
  β : Multiset (G → Circle)                          -- relation (O) is the multiset
  isChr : ∀ b ∈ β, IsChr H b
  ne_one : ∀ b ∈ β, b ≠ 1                            -- nontrivial characters
  card_pos : 0 < card β      card_le : card β ≤ n    -- 1 ≤ r ≤ n
  gen : ∀ x ∈ H, (∀ b ∈ β, b x = 1) → x = 1         -- "β generates H^∨" := trivial common kernel
abbrev FreeSym G n := Sym G n →₀ ℤ                   -- free abelian group SC_n(G)
```

**Decision to flag:** "`β` generates `H^∨`" is stated as *"no `x ≠ 1` of `H` is killed by all `b ∈ β`"*. For finite
abelian `H` the two are equivalent by Pontryagin duality (annihilator of `⟨β⟩` = common kernel); this form is stable under
restriction to subgroups, which is what lets `Ψ` and `Φ` be written without duality. The equivalence itself is **not** proved
here (R4 §3: Mathlib has no annihilator lemma).

```lean
def ZF (s : Sym G n) (K : Subgroup G) : Prop := ∀ b ∈ s.β, res K b ≠ 1   -- "β|_K has no zero"
def Sym.restr (s) (K) (hK : K ≤ s.H) (hz : ZF s K) : Sym G n               -- (K, Y, β|_K)
def rF (s) (K) : FreeSym G n   -- = (K,Y,β|_K) if K ≤ H and ZF s K, else 0   (the paper's zero convention)
def Psi : FreeSym G n →ₗ[ℤ] FreeSym G n   -- s ↦ ∑_{K ≤ H} rF s K
def Phi : FreeSym G n →ₗ[ℤ] FreeSym G n   -- s ↦ ∑_{K ≤ H} μ(K,H) • rF s K,  μ = IncidenceAlgebra.mu of Subgroup G
```

### 1.3 Theorems (target list, in dependency order)

| id | statement | roadmap item |
|---|---|---|
| T1 | `Psi_Phi : Psi ∘ₗ Phi = LinearMap.id`, `Phi_Psi : Phi ∘ₗ Psi = LinearMap.id` (any finite group `G`, any `n`) | L3 + L4 (and L2′: not needed — see §3) |
| T2 | `lemmaB : (∀ x ∈ H, δ x = 1 → b x = 1) ↔ ∃ m : ℤ, b = δ ^ m` for characters `b, δ` of a finite subgroup `H` | L6 |
| T3 | `Rel θ`, the relations (V), (4.1), (4.2) as an inductive predicate (`θ = true`: with the `Θ₂` term, i.e. `BC`; `θ = false`: without, i.e. `BC′`, relation (B2′)); `relCore θ := span {x \| Rel θ x}` | L5 |
| T4 | `Psi_maps : (relCore true).map Psi ≤ relCore false`  | L7 |
| T5 | `Phi_maps : (relCore false).map Phi ≤ relCore true` | L8 |
| T6 | `theorem52_core : (FreeSym G n ⧸ relCore true) ≃ₗ[ℤ] (FreeSym G n ⧸ relCore false)` — Theorem 5.2 (first half) **for the relations (O), (V), (B2), without the conjugation relation (C)**; hence the full theorem for abelian `G` once `(C)` is shown trivial | L9 |
| T7 | (C): `Sym.conj`, `relC`, `Psi`/`Phi` preserve `relC`; `theorem52 : BC ≃ BC′` for all finite `G` | L5/L7/L8 (C-part) |
| T8 | `S₃`: `Psi = id`, `Phi = id`, `relCore true = relCore false` (as submodules), for every `n` | sanity check |

The relations, exactly as I will state them (symbols compared by `H`, `Y`, `β`; positions are the entries of the multiset
decomposition `β = b₁ ::ₘ b₂ ::ₘ rest`):

* **(V)** `single s 1` whenever `s.β = b ::ₘ b' ::ₘ rest` with `b * b' = 1`. (positions reading of the paper's (V), E3 in R4)
* **(4.1)** `single s 1 − single s′ 1` whenever `s.β = b ::ₘ b ::ₘ rest`, `s′.β = b ::ₘ rest`, same `H`, `Y`.
* **(4.2)** `b₁ ≠ b₂`, `δ = b₁ * b₂⁻¹`, `s.β = b₁ ::ₘ b₂ ::ₘ rest`, `s₁.β = δ ::ₘ b₂ ::ₘ rest`, `s₂.β = b₁ ::ₘ δ⁻¹ ::ₘ rest` (same `H`, `Y`):
  `single s 1 − single s₁ 1 − single s₂ 1 − Θ`, where for `θ = true`: `Θ = 0` if some `c ∈ s.β` lies in `⟨δ⟩` (`∃ m:ℤ, c = δ^m`), else `Θ = rF s H̄` with `H̄ = {x ∈ H | δ x = 1}`; and for `θ = false`: `Θ = 0`.
  (`s₁`, `s₂` are automatically symbols; they are hypotheses of the relation.)

The paper's `Θ₂` is the symbol `(H̄, Y, β|_{H̄})`; `rF s H̄` equals it exactly when `β|_{H̄}` is zero-free; T2 (Lemma B) shows that
this is the case iff no `c ∈ β` lies in `⟨δ⟩`.

## 2. Results (everything below is **PROVED**: `lake build` green per module, `#print axioms` = `propext, Classical.choice, Quot.sound`)

| module | what | roadmap item |
|---|---|---|
| `SNFCert/Roadmap/Thm52Sym.lean` | `IsChr`, `res`, `Sym`, `ZF`, `Sym.restr`, `rF`, `Psi`, `Phi`; **`Psi_Phi`, `Phi_Psi`**, `PsiEquiv` | L3, L4 |
| `SNFCert/Roadmap/LemmaB.lean` | `hom_pow_of_ker`, **`lemmaB`** (`b|_{ker δ} = 0 ↔ b ∈ ⟨δ⟩`) | L6 |
| `SNFCert/Roadmap/Thm52Rel.lean` | `theta`, `B2Ctx`, `Rel θ`, `relCore θ`; `rF_mem_V`, `rF_sub_mem_eq`, `B2Ctx.b2_term` (the case analysis), `weisner_sum`; **`Psi_maps_rel`**, **`Phi_maps_rel`**, `map_Psi_relCore`, **`theorem52_core`** | L5, L7, L8, L9 (no (C)) |
| `SNFCert/Roadmap/Thm52Conj.lean` | `cSub`, `cSubIso`, `cF`, `Sym.conj`, `relC`, `relBC θ`, `mu_cSub`, `rF_conj`, `Psi_conj`, `Phi_conj`; **`theorem52 : FreeSym ⧸ relBC true ≃ₗ[ℤ] FreeSym ⧸ relBC false`**; `relBC_eq_relCore_of_comm` (abelian `G`) | L5/L7/L8/L9 (with (C)) |
| `SNFCert/Roadmap/Thm52Decomp.lean` | generic `quotient_decomp` / `quotientDecomp` (quotient of `S →₀ ℤ` by a submodule generated fibre-wise ≃ product of fibre quotients); `relBC_false_gen_class`; **`BCprime_decomp`**: `BC′_n(G) ≃ ∏_{[H,Y]} (symbols of class [H,Y]) / (relations of BC′ lying in that class)` | L10 |
| `SNFCert/Roadmap/Thm52S3.lean` | `rF_bot`, `Psi/Phi_eq_id_of_minimal`, `relCore_true_eq_false_of_minimal`, `S3_minimal`, **`S3_Psi_eq_id`, `S3_Phi_eq_id`, `S3_relCore_eq`** | sanity check |
| `SNFCert/Roadmap/Thm52Example.lean` | `c2Sym`: an explicit symbol of `SC₁(C₂)` (non-vacuity of `Sym`) | sanity check |

**Theorem (paper Thm 5.2, first half; `Thm52Conj.theorem52`).** For every group `G` with `Fintype (Subgroup G)` (e.g. finite) and every `n`,
`Ψ` induces an isomorphism `BC_n(G) := SC_n(G)/(C,V,(4.1),(4.2)) ≃ BC′_n(G) := SC_n(G)/(C,V,(4.1),(B2′))`, with inverse induced by `Φ`.
For abelian `G`, `(C)` is empty (`relBC_eq_relCore_of_comm`) and this is `theorem52_core`.
This is the "key theorem" `BC_n(G) ≃ BC′_n(G)` of R4 §7.3 (L0–L9), **now formal at the level of the abstract definition**.

### 2.1 The proofs in my own words (so the student can defend them)

1. **`Psi_Phi`, `Phi_Psi` (L4).** `Ψ(s) = Σ_{K ≤ H} rF s K`, `Φ(s) = Σ_{K ≤ H} μ(K,H)·rF s K`, with `rF s K = (K,Y,β|_K)` or `0`.
   Key facts: `(s|_K)|_J = s|_J` for `J ≤ K` (`rF_restr`) and "if `β|_K` has a zero, so does `β|_J` for `J ≤ K`" (`ZF.anti`), so
   `Ψ(rF s K) = Σ_{J ≤ K} rF s J` and `Φ(rF s K) = Σ_{J ≤ K} μ(J,K) rF s J` for `K ≤ H`. Then swap the double sum
   (`sum_swap_Iic`) and use `Σ_{K ∈ [J,H]} μ(K,H) = δ_{J,H}` (`sum_Icc_mu_left`) resp. `Σ_{K ∈ [J,H]} μ(J,K) = δ_{J,H}` (`sum_Icc_mu_right`).
   **I never build the poset of symbols** (R4's L2′/L3): the Möbius inversion is done fibre-wise on the subgroup lattice of `G`, where `μ(K,H)` is Mathlib's.
2. **Lemma B (L6).** `δ(H)` is a finite subgroup of `Circle`, hence cyclic (Mathlib `isCyclic_of_injective_ringHom` for `Circle → ℂ`), with generator `ζ = δ(h₀)`;
   `b(h₀)^N = 1` for `N = ord ζ` because `h₀^N ∈ ker δ`; in `ℂ`, `ζ` is a primitive `N`-th root (`IsPrimitiveRoot.orderOf`), so `b(h₀) = ζ^i`
   (`IsPrimitiveRoot.eq_pow_of_pow_eq_one`); finally for `x ∈ H`, write `δ(x) = ζ^j`, then `x h₀^{-j} ∈ ker δ`, so `b(x) = b(h₀)^j = (δ(x))^i`.
3. **`Ψ` respects the relations (L7).** `(V)`: every term `rF s K` of `Ψ(s)` still contains the pair with product `1`. `(4.1)`: `ZF` is the same for `(b,b,rest)` and `(b,rest)`.
   `(4.2)` with `Θ₂`: `Ψ(s) − Ψ(s₁) − Ψ(s₂) − Ψ(Θ₂) = Σ_{K ≤ H} t_K` with `t_K = 0` for `K ≤ H̄` (there `β₁|_K, β₂|_K` contain `δ|_K = 1`, and `Ψ(Θ₂)` supplies exactly the terms
   `rF s K`, `K ≤ H̄`), and for `K ⊄ H̄` `t_K = rF s K − rF s₁ K − rF s₂ K` is a relation of `BC′`: case (b) both `b₁|_K, b₂|_K` nontrivial: relation (B2′) for the restricted symbols; (a) another entry trivial: all three vanish;
   (c) `b₁|_K` trivial: only `rF s₁ K` survives and its multiset contains `δ|_K = (b₂|_K)^{-1}` and `b₂|_K`, so (V) kills it; (d) symmetric. **The paper's text only treats (b)** (it says "`β₁|,β₂|,β|` zero-free", which is not true in (c),(d)).
4. **`Φ` respects the relations (L8).** `Φ(s) − Φ(s₁) − Φ(s₂) = Σ_{K ≤ H} μ(K,H)·e_K` with `e_K = rF s K − rF s₁ K − rF s₂ K`; claim `e_K − rF s (K ∩ H̄) ∈ R_BC` for every `K ≤ H` (same four cases; (b) now uses relation (4.2) **with** `Θ₂`, restricted to `K`, whose correction term is `(K ∩ H̄, Y, β|_{K∩H̄})`);
   the leftover `Σ_{K ≤ H} μ(K,H)·rF s (K ∩ H̄) = Σ_J (Σ_{K ≤ H, K∩H̄ = J} μ(K,H)) rF s J = 0` by **Lemma 2.1** (`lemma_2_1'`, R4), applicable because `H̄ ⊉ H` (`B2Ctx.not_le`, this is where `b₁ ≠ b₂` enters).
5. **(C) (Thm52Conj).** `K ↦ gKg⁻¹` is an order automorphism of the subgroup lattice (`cSubIso`), so it preserves `μ` (`mu_cSub`, by R4's `mu_map`) and commutes with restriction (`conj_restr`), giving `Ψ,Φ(single s − single s^g) ∈ relC`.
6. **`theorem52`.** `Ψ(R_BC) ⊆ R_BC′`, `Φ(R_BC′) ⊆ R_BC` and `ΨΦ = id` give `Ψ(R_BC) = R_BC′` (`R′ = Ψ(Φ R′) ⊆ Ψ(R) ⊆ R′`), then `Submodule.Quotient.equiv`.

### 2.2 S₃ sanity checks (brief item 2)

* `S3_minimal`: for `S₃ = Perm (Fin 3)`, every symbol has `H` of prime order (abelian ≠ 1, ≠ ⊤, order divides 6, so 2 or 3), so its only subgroups are `1`, `H`.
* `S3_Psi_eq_id`, `S3_Phi_eq_id`: for **all** `n`, `Ψ = Φ = id` on the abstract `FreeSym`.
* `S3_relCore_eq`: `relCore true = relCore false` literally (`Θ₂` is `0` because `H̄ = 1`).
These are the abstract versions of R4 §4 ("`Ψ` is the identity on the 11 symbols of `SC₂(S₃)` and `BC₂′(S₃) = BC₂(S₃)`") and agree with `python3 -I scripts/r4_psi_check.py` (re-run now: `ALL OK`; `S3 n=2,3: Psi != id on 0 symbols, R_BC == R_BC' as lattices: True`; the three `False` rows — C₂×S₃, C₃×C₃, C₂×C₄ at `n=2` — are the groups where `Θ₂` matters, and `theorem52` says the quotients are isomorphic anyway).
* **Not done:** connecting the *abstract* `S₃`-symbols with the 11 columns of `PsiS3` (that is the "bridge", §3).

## 3. What remains, with sizes (my estimates, not measured)

| id | item | size | difficulty / blocker |
|---|---|---|---|
| **Bridge** | `FreeSym ⧸ relBC true ≃ BCModel n E` for concrete `G`: send the model's symbol (value lists mod `D`) to `Sym` via `x ↦ exp(2πi v/D)`; show *every* `Sym G n` is of this form (completeness of `T.subgroups`/`T.chars`, the unproved item 1 of C9's T4) | 400–800 | **hard**: needs the completeness proofs of C9 (subgroups, characters) and that `Sym G n` is finite |
| ~~L10~~ | **DONE** (`Thm52Decomp`): decomposition (5.2) of `BC′` along classes `[H,Y]` (only `θ = false`: the `Θ₂` symbol has `H̄ ≠ H`). What is still missing for the *paper's* form is identifying each block `(class [H,Y])/(relations)` with `B_n(H)/(C_{(H,Y)})` — that is L11 | 0 | — |
| L11 | Lemma 5.1, needs the *operational* `B_n(H)` (R4 E1/E2: `(b,b,…)=(0,b,…)`, `(b,−b,…)=0` for `b ≠ 0`) as a new REVIEW definition | 300 | medium–hard |
| L12 | Julia's block matrix presents `⊕ B_n(H)/(C_{(H,Y)})` (port of `bc_structure.g` + `bn_quotient`) | 400 | medium; optional |
| gen | "`β` generates `H^∨`" `⇔` "trivial common kernel" (Pontryagin duality; used as the *definition* of `Sym.gen`) | 100–150 | medium (counting, or `AddChar.doubleDualEquiv` + a quotient character) |
| L1b | Corollary 2.2 (Prop. 6.2 only) | 60 | easy–medium |
| L2′ | **no longer needed** (the symbol poset is bypassed; μ is always `μ` of `Subgroup G`, plus `mu_cSub`) | 0 | — |

## 4. Where this deviates from the plan of §1 / R4 (be aware)

* **No poset of symbols and no `Fintype (Sym G n)`**: not needed, see 2.1 (1). `Sym G n` is not finite as a type of functions into `Circle` without further argument.
* **`Rel` with existential witnesses** (`s₁`, `s₂`, `s′`, `Hb`) instead of constructing them: the relation set is the same as the paper's (the witnesses are always symbols; `H̄` is determined by the formula in `hHb`), but one has to *trust* this sentence. The "constructed" version would need `s₁, s₂ ∈ Sym` proofs (generation is inherited: a common zero of `δ,b₂,rest` is a common zero of `β`).
* **Θ₂ in the definition is the paper's** (`if some c ∈ β lies in ⟨δ⟩ then 0 else (H̄,Y,β|_{H̄})`), written `theta true`; I proved `theta_true_eq : theta true s δ Hb = rF s Hb` (so the proofs run on the zero-convention form) using only the *easy* direction of Lemma B. The hard direction (`lemmaB`) is what shows the `else` branch is a genuine symbol; it is **not used** by `Psi_maps_rel`/`Phi_maps_rel` — it is there for the faithfulness of the definition (the model's `side_condition_iff` in C9 is its computational twin).
* **(C) is not part of `Rel`** but of `relBC θ = relCore θ ⊔ relC`, so that `theorem52_core` (no conjugation) is a separate theorem.
* `relBC` has the hypothesis `[Fintype (Subgroup G)]` only through `Psi`/`Phi`; `lemmaB` needs `[Finite G]`. No other finiteness is used.

## 5. What I did not do / could not verify

* The *bridge* between the abstract `BC` and `BCModel` (§3), hence nothing here says that the model/Julia's matrices compute `BC_n(G)` for a given group; `theorem52` is a statement about the abstract definition, which is (by construction and by `docs/spec/bc_definition.md`) the paper's, up to the decisions flagged in §1.2 (generation, positions reading of (V), existential witnesses).
* L11, L12, Corollary 2.2.
* I did not re-read the paper this session (R4 did); the only paper-derived details used are the ones R4 recorded (§6.1/6.2 of `R4_formal_roadmap.md`). The finding "the paper's case analysis for `Ψ` omits (c),(d)" is mine (DERIVED + now PROVED in Lean as `b2_term`), and is consistent with the Python check.
* Timings: individual module times were not recorded except `Thm52Sym` ≈ 90 s and `LemmaB` ≈ 115 s on this (loaded, shared) machine including the Mathlib import; the others compiled in a few minutes each. The full `lake build` of the root was **not** re-run on this branch (see the PR description for what was run).

## 6. Reproduce

```bash
export PATH="$HOME/.elan/bin:$PATH"
bash scripts/cloud_bootstrap.sh
lake build SNFCert.Roadmap.Thm52Sym SNFCert.Roadmap.LemmaB SNFCert.Roadmap.Thm52Rel SNFCert.Roadmap.Thm52Conj \
           SNFCert.Roadmap.Thm52Decomp SNFCert.Roadmap.Thm52S3 SNFCert.Roadmap.Thm52Example      # axioms are printed at the end of each file
python3 -I scripts/r4_psi_check.py                                    # the Python evidence (ALL OK)
grep -n "sorry\|native_decide\|^axiom\|admit" SNFCert/Roadmap/Thm52*.lean SNFCert/Roadmap/LemmaB.lean   # no hit
```
