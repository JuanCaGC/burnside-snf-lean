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

## 2. Progress log (updated while working)

* **T1 PROVED** (`SNFCert/Roadmap/Thm52Sym.lean`, commit on this branch). `#print axioms`: `propext, Classical.choice, Quot.sound`.
