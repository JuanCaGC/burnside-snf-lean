# B2 — the S₃ bridge: abstract `BC₂(S₃)` ≃ `BCModel 2 s3E` (branch `claude/b2-s3-bridge-8bee44`)

Labels: **PROVED** = the file compiles with `lake env lean`, no `sorry`, `#print axioms` = `propext, Classical.choice, Quot.sound`
(printed at the end of `SNFCert/Roadmap/BridgeS3.lean`); **MEASURED** = a number I measured; **READ** = checked by reading only;
**NOT DONE** = not attempted. Written by Claude (AI-assisted); every statement marked `REVIEW:` in the file is for the student to read.

## 1. What was closed

R7 proved Theorem 5.2 for the *abstract* definition of `BC` (`Sym G n`: `H` a Mathlib `Subgroup`, `β` a multiset of
Circle-valued characters, relations `relBC` = (C), (V), (4.1), (4.2) with `Θ₂`) but nothing connected that definition to the
*executable* model `BCModel n E` (symbols = lists of indices, characters = `ℤ/D`-valued lists) whose matrices Julia/Lean check.
B2 builds the connection for **one concrete group, `G = S₃ = Equiv.Perm (Fin 3)`, `n = 2`**, so that `S₃` now goes end to end:

```
paper's definition (abstract, R7)  ==(B2, bridge_S3)==>  BCModel 2 s3E  ==(BC2_S3, kernel SNF)==>  ℤ/2
```

New file: `SNFCert/Roadmap/BridgeS3.lean` (lib `SNFCertScale`; it imports `SNFCert.BC.BC2S3`, see §5). R7/B1/BC files untouched.

| item | Lean name | status |
|---|---|---|
| the 11 abstract symbols `φ j : Sym S₃ 2`, `H = Hk (hh j)` (subgroup with the model's index list), `Y = H`, `β = ch` of the model's value lists (`x ↦ ζ^{value}`, `ζ = exp(2πi/6)`, extended by `1` off `H`) | `φ`, `Hk`, `ch`, `val` | PROVED |
| `φ` injective | `φ_inj` | PROVED |
| **completeness**: every abstract `s : Sym S₃ 2` equals some `φ j` (`H` is one of the 4 subgroups, `Y = H`, nontrivial characters are the model's, `|β| ∈ {1,2}`) | `sym_eq_phi`, `φ_surj`, `φeq : Fin 11 ≃ Sym S₃ 2` | PROVED |
| `SC₂(S₃) ≃ₗ ℤ¹¹` (`Finsupp`), `single (φ j) 1 ↦ e_j` | `fe`, `fe_single` | PROVED |
| `⊆`: each abstract generator ((V), (4.1), (4.2) with *any* witnesses, (C) for every `g` and every symbol) maps into the row span of the model's 26×11 matrix | `fwd_V`, `fwd_E`, `fwd_B`, `fwd_C` | PROVED |
| `⊇`: each of the 26 rows of the model's matrix is the image of an element of the abstract relation lattice | `bwd_V`, `bwd_E`, `bwd_B`, `bwd_C`, `rows_cases` | PROVED |
| **equality of the two relation lattices** | `map_relBC_eq : (relBC true).map fe = rowSpan A` | PROVED |
| **Stage 1**: `FreeSym S₃ 2 ⧸ relBC true ≃+ BCModel 2 s3E` | `bridge_S3` | PROVED |
| Stage 2: `FreeSym S₃ 2 ⧸ relBC true ≃+ ZMod 2` (composition with `BC2_S3`) | `BC2_S3_abstract` | PROVED |
| Stage 2: same for `BC′₂(S₃)` (`relBC false`), once through R7's `theorem52` and once by `relBC true = relBC false` | `BCprime2_S3_abstract`, `relBC_true_eq_false` | PROVED |
| the 11 symbols satisfy the paper's literal "β generates H^∨" (B1: `Sym.generates`) | `φ_generates` | PROVED |
| the model's `symbols 2` list *is* `encode j` (`H` lists, `β` value lists) for `j = 0..10`; the 5 value tables are `isHom` for exponent 6; `Hidx h ∈ subgroups` | `symbols_tie`, `chrTab_isHom`, `Hidx_mem_subgroups` | PROVED (`decide +kernel`) |

## 2. The design (how the proof is organised, in my words)

* **No dependent-type bookkeeping.** `ch c : S₃ → Circle := fun x => ζ ^ val c x`, where `val c x` is *literally the model's*
  `Chr.val (Hidx (cH c)) (chrTab c) (idx x)` for `x ∈ H` (and `0` off `H`). So an abstract character is "the model character, read
  as an exponent of `ζ_6`". The five characters that occur are `chrTab = [[0,3],[0,3],[0,2,4],[0,4,2],[0,3]]` on the subgroups
  `⟨(2 3)⟩, ⟨(1 2)⟩, A₃, A₃, ⟨(1 3)⟩` (cf. `certs/oracle/direct_symbols_S3_n2.txt`).
* **Everything finite is a statement about naturals mod 6.** `ζ^a = ζ^b ↔ a % 6 = b % 6` (`ζ_pow_eq_iff`, from `orderOf ζ = 6`),
  hence `ch c * ch c' = 1`, `ch c₃ = ch c₁ * (ch c₂)⁻¹`, `cF g (ch c) = ch c'` (conjugation) are *decidable* statements on the table
  `val : Fin 5 → S₃ → ℕ` and are checked by `decide +kernel` (`ch_mul_eq_one`, `ch_sub`, `cact_spec`, `csub_spec`).
* **Completeness is the only place where real mathematics of `S₃` enters:** (i) a nonzero abelian subgroup is one of four
  (`H_cases`: it contains `x ≠ 1`, is inside `Z(x)`, and `Z(x)` = `⟨x⟩`, by `decide`); (ii) `Y = H` (`Z(H) ≤ H`, `cent_le`); (iii) a nontrivial
  `IsChr` function on `Hk h` equals one of the model's characters (`chr_cases`: `b(g)^6 = 1` ⇒ `b(g) = ζ^k` by `IsPrimitiveRoot.eq_pow_of_pow_eq_one`,
  then `b(g^n) = b(g)^n`); (iv) a multiset of such characters with `1 ≤ card ≤ 2` is one of the 11 (`exists_col`).
* **The two inclusions.** Since `φ` is a bijection, an abstract relation instance (V)/(4.1)/(4.2) with arbitrary witnesses
  `b, b′, rest, s₁, s₂, Hb` is translated through `ψ = φ⁻¹` into the combinatorial data `(c, c′)` ∈ `Fin 5` (`fwd_two`, `fwd_one`; `rest = 0` because `|β| ≤ 2`).
  In (4.2) the correction term `Θ₂` vanishes (R7's `theta_true_eq_zero_of_minimal`, since every `H` of `S₃` has only the subgroups `1`, `H`). The
  finite statements "`vV c c′` / `vE c` / `vB c₁ c₂` / `vC j g` is a row of the model's matrix whenever it is well-formed" (`inRows_*`)
  and "every row of the model's matrix is of one of these four forms" (`rows_cases`) are `decide +kernel` on the exported matrix
  `Data.BCModelS3.A` (which `BC2S3.S3_rows_dense` proves is the relation matrix *computed by the model*).
* **Gluing.** `Submodule.Quotient.equiv` along `fe`, then `A = relMatrix 26 11 S3rows` (`BC2S3.S3bc_A`) and `PresentedGroup` size
  rewriting (`presented_congr`, as in `BC2_S3`).

## 3. What is by finite computation and what generalises

* **By finite computation (S₃-specific, not reusable as is):** the table `Hidx`/`chrTab`/`mmL`/`hh`; closure of `Hk h` under products/inverses;
  `val` is additive mod 6 on `Hk (cH c)`; `x^6 = 1`; the action of `g ∈ S₃` on the five characters (`cact_spec`); every `decide` in `inRows_*`, `rows_cases`;
  `symbols_tie`; `H_cases` (the four subgroups).
* **Generalises (modulo B3/B4/B6):** the *shape* of the argument — abstract symbol ↔ model symbol (`φ`/`ψ`), characters as `ζ_D^{value}`, `ζ_D^a = ζ_D^b ↔ a ≡ b (D)`,
  decidable translation of the relation vectors, comparison with the rows by `decide`, `Quotient.equiv` along the symbol bijection.

## 4. What B3 / B4 / B6 still have to supply for an arbitrary `G`

* **B3** (general characters): for arbitrary finite `G` and abelian `H ≤ G`, `Hom(H, Circle) ≃ {χ : H → ℤ/D homomorphisms}` via `x ↦ ζ_D^{χ x}`; completeness of `GTab.chars`
  (every character appears) and that `Chr`-lists are exactly the homs. Here this is `chr_cases` + `val_hom` for 5 characters, by hand.
* **B4** (subgroups): `mem_subgroups_iff`, i.e. every `Subgroup G` appears as an element of `T.subgroups` (here `H_cases` + 4 explicit `Hk h`).
* **B6** (general bridge): replace the 11-element bijection by `Sym G n ≃ {model symbols}` for any `GroupEnum`; the translation of (C), (V), (4.1), (4.2) with arbitrary witnesses
  (here `fwd_*`/`bwd_*` use `rest = 0` from `|β| ≤ 2`, `Θ₂ = 0` from minimality of `H`; both are false in general — C₂×S₃, `n ≥ 3`, groups with `H` non-prime order need the real `Θ₂`
  and the `β|_{H̄}` bookkeeping, i.e. the model's side condition `side_condition_iff` of C9).
* Independence of the enumeration order (B5) is not touched: `s3E` is a fixed enumeration; the theorem is about that model.

## 5. Layering note

`BridgeS3.lean` is in `SNFCertScale` (glob `SNFCert.Roadmap.+`) but imports `SNFCert.BC.BC2S3` (Examples lib) for `BC2_S3`, `S3bc_A`, `S3_shape`, `S3rows`, and `SNFCert.Data.BCModelS3` through it.
This adds one violation `SNFCert.Roadmap.BridgeS3 -> SNFCert.BC.BC2S3` to `scripts/layers_known.txt` (same pattern as the six existing Roadmap → Examples lines; unavoidable because
the bridge is *about* the model computed by `BC2S3`; moving `BridgeS3` to the Examples lib would be the clean fix and was not done to keep `lakefile.toml` untouched).

## 6. What was *not* done / caveats (honest)

* Only `S₃`, only `n = 2`, only the enumeration `s3E`. `Y = H` is *proved* (not assumed) for S₃. For `n = 3` the same method works but the finite tables grow (18 symbols) — not attempted.
* The group `BCModel 2 s3E` is identified with the abstract group **as abstract groups** (`≃+`); I did not state that the bijection `φ` matches Julia's *symbol labels* beyond `symbols_tie`
  (which compares `H`-index lists and `β` value lists of the model with `encode j` computed from `Hidx`/`chrTab`).
* `ζ_6` is `Circle.exp (2π/6)`; the isomorphism class of the abstract group does not depend on that choice, but the *symbols* `φ j` do (they are concrete functions).
* The statements `bridge_S3`, `map_relBC_eq` and the definitions `Hk`, `ch`, `val`, `φ`, `fe` carry `REVIEW:` docstrings; **the student should check** (a) that `Hidx`/`chrTab` are the model's data (they are — `symbols_tie`),
  and (b) that R7's `Sym`/`Rel` (reviewed separately) is the paper's definition: B2 proves the model equals R7's abstract group, it does not re-audit R7's reading of the paper.
* Timings (MEASURED, loaded 24 GB shared machine, other Lean sessions running): `lake env lean SNFCert/Roadmap/BridgeS3.lean` ≈ 3 min wall but ≈ 14 s user CPU (mostly swapping/contention); on an idle machine the file took 5–7 s until the last two parts were added. The file is ≈ 775 lines (about twice the 400-line estimate; the extra is docstrings, the ⊆/⊇ lemmas and the Stage 2/tie additions).

## CI summary (`bash scripts/ci.sh`, run once at the end)
```
PASS  lake build (40s)
PASS  forbidden tokens (0s)
PASS  axioms gate (7s)
PASS  python suites (15s)
PASS  layer check (0s)
CI: ALL GATES PASSED
```
`#print axioms` of `bridge_S3`, `BC2_S3_abstract`, `BCprime2_S3_abstract`, `symbols_tie`: `propext, Classical.choice, Quot.sound` (printed at the end of the file).

## 7. Reproduce
```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean SNFCert/Roadmap/BridgeS3.lean       # prints the axioms of bridge_S3 at the end
grep -n "sorry\|native_decide\|^axiom" SNFCert/Roadmap/BridgeS3.lean   # no hit
```
