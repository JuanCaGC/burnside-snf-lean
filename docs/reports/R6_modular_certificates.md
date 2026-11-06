# R6 — Certificates for the modular structure of `B_n(𝔽_p^r)` as a `GL_r(𝔽_p)`-module

Branch `claude/zealous-faraday-yqci35`. Labels: **MEASURED** (a command I ran, output quoted), **COMPUTED** (a program says so, not
independently re-derived), **PROVED** (Lean build green, or a proof written out here), **READ** (taken from a source I actually read — named),
**CONJECTURE**. Everything below is exact integer / modular / rational arithmetic; no floating point anywhere.

## 0. Summary

1. **The model is validated before anything is certified.** `scripts/modcert/bn.py` builds `B_n(𝔽_p^r)` (symbols, relations (O),(B),(V),(4.1), action of
   `GL_r(𝔽_p)` by the contragredient). It reproduces every number I could find in the Julia `REPORT.md` (commit `055d1b5`): `B_2(𝔽_2²)=(ℤ/2)²`,
   `ℤ⁷`, `(ℤ/5)²×ℤ⁴⁶`, `(ℤ/14)³×ℤ¹⁵⁹`, p = 11, 13, **17, 19, 23** (free ranks 855, 1602, 4424, 6759, 14047 and the torsion groups), `(ℤ/2)⁸` (N=28),
   `(ℤ/2)⁶⁴` (N=840), and the whole-group values `BC_2(𝔽_3²)=ℤ¹⁵`, `BC_3(𝔽_3²)=ℤ³`, `BC_3(𝔽_3³)=ℤ¹⁴⁴`, `BC_2(𝔽_5²)=…×ℤ⁷⁰` via formula (6.1) (§2).
2. **Certificate A** (the action is well defined): `R·P_g = X_g·R` for generators and their inverses; 7 certificates up to `(p,r,n)=(2,4,4)`, `(7,2,2)`; checked by a
   stand-alone Python checker (**MEASURED**). In Lean the *general soundness theorem* is **PROVED** (`actionMap`, `actionEquiv : Coker R ≃ₗ[ℤ] Coker R`, for any integer `X`
   with `R·P = X·R`), but only **2 instances** are kernel-checked (`(p,r,n) = (2,2,2)` and `(3,2,2)`, §4.5); the other 5 certificates are checked by Python only. The Lean
   "action" is a certified automorphism of `Coker R` (a permutation of generators preserving the relation lattice): there is no `GL_r(𝔽_p)` in Lean and no link to `B_n`/`BC` as
   defined in `SNFCert/BC/Model.lean` (audit finding F2 of `C10_audit_merged.md`, reworded in task A3).
3. **Certificate B** (composition series over `𝔽_ℓ` with a Norton irreducibility certificate for every factor): 8 certificates, `ℓ=p` and `ℓ≠p`.
   `p=2`: `M⊗𝔽₂` irreducible of dimension `2, 8, 64` (`r=2,3,4`). `p=3,r=n=2`: factors `3,2,2` mod 3 and `3,4` mod 73. `p=5,r=n=2`: 16 factors mod 5, `6,6,6,6,6,5,6,5` mod 241.
4. **Steinberg characterisation (`p=2`, `r=2,3,4`)**: explicit isomorphism `M⊗𝔽₂ ≅ St₂` where `St₂ = 𝔽₂[G]·e_apartment ⊂ 𝔽₂[Flags]` is built **from its definition**, plus a vector whose
   `U`-orbit spans (restriction to the Sylow `U` is the regular module). This **does not use** "the Steinberg module is the unique simple module of dimension `|G|_p`" (§4.3: that sentence is false for `GL_r(𝔽_p)`, `p>2`).
5. **New, not in the Julia notes:** `B_3(𝔽_3²)⊗𝔽₃ ≅ St⊗det` and `B_4(𝔽_3³)⊗𝔽₃ ≅ St⊗det` (dimensions 3 and 27; certified isomorphisms; not `≅ St`, shown by a trace). First odd-`p`, `r=3` instance.
6. **`p=3` ordinary classification** `B_2(𝔽_3²)⊗ℚ = (St⊗sgn∘det) ⊕ Ind_B^G(1⊗sgn)` (degrees 3 + 4): independent exact-arithmetic character certificate, nothing looked up (§4.4). Agrees with the Julia claim.
7. **Lean (Tier 2 + 3):** `SNFCert/Modular/{Action,Perm,Chain,Reduction,Norton}.lean`, generated instances `Data/P2R2N2L2`, `Data/P3R2N2L3`; **full `lake build` green** (9096 jobs, 394 s, 8.8 GB peak), axioms only `propext, Classical.choice, Quot.sound`, no `sorry`/`native_decide`. Norton's criterion is **proved in Lean** (abstract, any field).
8. **What remains trusted** (details in §1): the *model* `bn.py` (validated numerically, not proved equal to the paper's `B_n`); the Python checkers; the export `Python → Lean data`; the Norton theorem is **not yet wired** to a matrix instance in Lean; `M = M⊗𝔽₂` for `p=2` is MEASURED (own Smith form), not certified.
9. arXiv **is reachable** from this environment: I read the abstract and the PDF of 2112.12801 (§3–§6.1) and used them instead of only the student's notes (§5).
10. Two honest negatives: no source on MeatAxe/Norton or `GL_n(𝔽_q)` modular theory could be read (§5); no `r=3` odd-`p` multi-constituent analysis beyond what is listed.

## 1. Exactly what remains trusted

| # | trusted item | where | how it is checked / what would close it |
|---|---|---|---|
| T1 | `bn.py` **is** `B_n(𝔽_p^r)` and the action is the intended one (contragredient `g ↦ g^{-T}` on characters) | `scripts/modcert/bn.py` (docstring starts `REVIEW:`) | **COMPUTED** agreement with about 20 Julia numbers (§2) and with the paper's formula (6.1). **Not proved.** Closing it = defining `B_n(𝔽_p^r)` inside Lean from characters (the C2/C9 `BC` model is for general finite `G`; it is *not* connected to this work). |
| T2 | the paper's `B_n` of Thm 5.2 is the one with (V) + (4.1) and **no** `Θ₂` term; zero characters pad short symbols | `bn.py` docstring; paper §4–§5 (**READ**, arXiv PDF), Julia `bn_quotient` (**READ**) | by inspection; a reader must confirm (B2′) = relation (5.1)/(4.2) without `Θ₂` for abelian `H` |
| T3 | Python checkers are correct (`fplin.py`, `modules.py`, `norton.py`, `steinberg.py`, `cert_*.py`) | exact arithmetic (`scripts/modcert` is ≈ 1700 lines in all, tests and producers included) | 31 unit tests including **negative** tests (corrupted `X`, `T`, `Φ`, `v`; non-generating generators; reducible module with a fake Norton certificate; wrong twist) |
| T4 | Lean instance data = Python data (`export_lean.py` writes `SNFCert/Modular/Data/*.lean`) | generated, never hand-edited | the Lean kernel re-checks every equation (`decide +kernel`); only the *identity* of the matrices with `bn.py`'s is by construction |
| T5 | Norton's criterion in Lean is **not applied** to a matrix instance | `Norton.lean` | obstacle in §7 |
| T6 | `St_ℓ := 𝔽_ℓ[G]·e` is the Steinberg module | §4.3 | **READ** arXiv:2605.06499 Def. 2.5 + Thm 2.6 (Solomon–Tits): `St(V)=H̃_{n−2}(Tits building)` is generated by the apartment classes, and the apartment cycle is exactly my `e`; over `𝔽_ℓ` this uses the universal coefficient theorem (textbook, not re-read). Dimension `p^{r(r-1)/2}` is **checked** in every instance. |
| T7 | `M = M⊗𝔽₂` for `p=2` (i.e. `B_n(𝔽₂^n)` is elementary abelian) | own Smith form `intlin.py` + Julia | **MEASURED** only (`(ℤ/2)^2, (ℤ/2)^8, (ℤ/2)^64`); not a certificate |
| T8 | character theory used in §4.4 (orthogonality, norm-1 genuine character irreducible, character determines the module, induced-character formula) | textbook | **not re-read** here |
| T9 | identification of composition **factors up to isomorphism** and multiplicities | – | only **dimensions** are certified (plus the Steinberg isomorphisms); multiplicities in the `p=5` rows are not certified |

## 2. Validation of the model against the Julia repository (before certifying anything)

Source of the reference numbers: `vendor/groups/bc/REPORT.md` (clone at commit `055d1b5`, read-only, gitignored).
Run: `python3 -m unittest scripts.modcert.tests.test_validate_bn` (12 tests, 0.7 s) and `data/modcert/validation_large_p.txt`.

| case | Julia REPORT | `bn.py` + own Smith form | |
|---|---|---|---|
| `B_2(𝔽_2²)` | `(ℤ/2)²` | `(ℤ/2)²` | MEASURED |
| p=3,5,7 (`r=n=2`) | `ℤ⁷`; `(ℤ/5)²×ℤ⁴⁶`; `(ℤ/14)³×ℤ¹⁵⁹` | same | MEASURED |
| p=11, 13 | `855`, `1602` with `(ℤ/5)⁵(ℤ/11)⁵`, `(ℤ/7)⁶(ℤ/13)⁶` | same | MEASURED |
| p=17, 19, 23 | free rank `4424`, `6759`, `14047`; torsion `(ℤ/4)⁸(ℤ/3)⁸(ℤ/17)⁸`, `(ℤ/3)⁹(ℤ/5)⁹(ℤ/19)⁹`, `(ℤ/2)¹¹(ℤ/11)¹¹(ℤ/23)¹¹` | ranks `4424, 6759, 14047`; `(ℤ/204)⁸`, `(ℤ/285)⁹`, `(ℤ/506)¹¹` (cyclic merge of the same groups: `204=4·3·17`, `285=3·5·19`, `506=2·11·23`) | MEASURED |
| `r=n=3`, p=2 | `N=28`, `(ℤ/2)⁸` | `N=28`, `(ℤ/2)⁸` | MEASURED |
| `r=n=4`, p=2 | `N=840`, `(ℤ/2)⁶⁴`, relation rank 776 | `N=840`, `(ℤ/2)⁶⁴`, 5040 distinct relation rows, `d = 840−776 = 64` over 𝔽₂ | MEASURED |
| `BC_2(𝔽_3²)`, `BC_3(𝔽_3²)`, `BC_3(𝔽_3³)`, `BC_2(𝔽_5²)` | `ℤ¹⁵`, `ℤ³`, `ℤ¹⁴⁴`, free rank 70 | `15, 3, 144, 70` assembled by (6.1) from my `B_n(𝔽_p^m)` and the number of pairs `H''⊆H'` (Gaussian binomials) | MEASURED |
| `B_n(𝔽_p^r)=0` for `n<r` (paper §6.1) | – | `N=0` (no generating symbol) | MEASURED |

*Note:* my Smith form returns invariant factors, the Julia table lists elementary divisors; the unit tests compare in primary-decomposition form (`primary()` in `test_validate_bn.py`). The p=17,19,23 rows are in `data/modcert/validation_large_p.txt` (1–5 s each) and are not in the unit tests.

**Julia-side claims I did not re-derive** (nothing found wrong, just not checked): the non-splitting of the `(ℤ/5)²` extension in `B_2(𝔽_5²)`, the `p=7` torsion-block formulas, and the `p=11,13,17` ordinary classifications.

## 3. Conventions that matter (the anti-homomorphism trap)

* Row vectors `v ∈ ℤ^N` (as in `SNFCert.Core`: `Coker R = ℤ^N ⧸ rowSpan R`). `P_g` is the permutation matrix `e_β P_g = e_{g·β}`; `φ_g(v) = v ᵥ* P_g`. Then `φ_g ∘ φ_h = φ_{gh}`, i.e. `P_h P_g = P_{gh}` (matrix order reversed). Lean: `actionMap_mul`.
* Module layer (column convention): `ρ_g := A_gᵀ` where `A_g` is the row-convention matrix of `φ_g` on `M⊗𝔽_ℓ`. Then `ρ_{gh} = ρ_g ρ_h` — a **homomorphism**. Test `test_action_is_homomorphism_on_module` checks `ρ(gh)=ρ(g)ρ(h)` on random pairs for `(2,2,2,ℓ=2)`, `(3,2,2,ℓ=3,73)`, `(2,3,3,ℓ=2)`. (This is the trap the Julia notes hit in §6.4/§7.2 of `07_modulo_GL.md`.)
* Group elements act on characters by `g^{-T}` (contragredient) — `bn.char_action`.

## 4. Evidence by tier

### 4.1 Certificate A — the action is well defined (`cert_a.py`, `SNFCert/Modular/{Action,Perm}.lean`)

* For each generator `g` of `GL_r(𝔽_p)` and for `g⁻¹`, a matrix `X_g` with `R·P_g = X_g·R`. Because the relation set of `bn.py` is defined `g`-equivariantly, `X_g` is a **permutation of the relation rows**; the certificate stores it. The checker (`cert_a.check`) recomputes `R`, `σ_g` from the matrix `g`, verifies `R P = X R` row by row **over ℤ**, that the generators (with inverses) generate a group of order `|GL_r(𝔽_p)|` (BFS), and that each generator's inverse is present.
* Files `data/modcert/certA_p{2,3,5,7}_…txt` (7). **MEASURED** check times 0.0–1.3 s. Largest: `(2,4,4)`: 840 symbols, 5040 relations, `|GL_4(𝔽₂)|=20160`.
* Lean (**PROVED**): `actionMap R P X h : Coker R →ₗ[ℤ] Coker R`, `actionMap_mul`, `actionMap_one`, `actionEquiv` (automorphism when `P·Q=1=Q·P`), and the cheap form `certA_of_perm` (`R·permMat σ = permMat π·R` ⇐ `∀ r c, R r (τ c) = R (π r) c`), which keeps the kernel work linear in `|R|`. Instances kernel-checked: `(2,2,2)` and `(3,2,2)` (`aut0, aut1, aut2 : Coker R ≃ₗ[ℤ] Coker R`).
* Honest scope: for a permutation action Certificate A is "the set of relations is closed under `g`" — easy, but it is exactly the statement "the action descends", and the Lean theorem is the general one (any integer `X`).

### 4.2 Certificate B — composition series and Norton irreducibility (`cert_b.py`, `norton.py`, `produce.py`)

*Format.* Adapted basis `T` (columns), block sizes `s_1…s_k`, and for each factor of dimension >1 a straight-line program for an element `a` of the algebra generated by the `ρ_g`, a vector `v` and a vector `w`. *Checker* (`cert_b.check`): recompute `M⊗𝔽_ℓ` and `ρ_g` from `R` (sparse RREF), check generation of `GL_r(𝔽_p)`, check `T` invertible and `T⁻¹ρ_gT` block upper triangular (this is `ρ_g B_i = B_i X_{g,i}` for nested `B_i`), and **Norton** on each diagonal block.

*Norton's criterion, with the proof I wrote and checked* (also `norton.py` docstring and `Norton.lean`). If `ker a=⟨v⟩`, `ker aᵀ=⟨w⟩`, `v` spins to `V`, `w` spins `V*` (under the transposed generators), then `V` is irreducible. Proof: let `0≠W<V` be stable. If `v∈W`, spin(v)⊆W≠V, contradiction. Else `a|_W` is injective, hence invertible, so `a` is singular on `V/W`, so `aᵀ` is singular on `Ann(W)=(V/W)*`, so `w∈Ann(W)`; `Ann(W)` is `ρᵀ`-stable and ≠ `V*`, contradiction with spin(w)=`V*`. (Needs nothing about the field.) The random search (`produce.analyze`) uses this: for any `a` with nullity exactly 1 on a reducible module, one of the two spins is proper, so it always finds a submodule.

| `(p,r,n)` | `ℓ` | `dim M⊗𝔽_ℓ` | composition factor dimensions (bottom first) | check time |
|---|---|---|---|---|
| (2,2,2) | 2 | 2 | 2 | 0.0 s |
| (2,3,3) | 2 | 8 | 8 | 0.0 s |
| (2,4,4) | 2 | 64 | 64 | 0.7 s |
| (3,2,2) | 3 (=p) | 7 | 2, 2, 3 | 0.0 s |
| (3,2,2) | 73 (≠p, ≡1 mod 24) | 7 | 4, 3 | 0.0 s |
| (3,2,3) | 3 | 3 | 3 | 0.0 s |
| (5,2,2) | 5 (=p) | 48 (=46+2 torsion) | 16 factors, sum 48 | 0.0 s |
| (5,2,2) | 241 (≡1 mod 120) | 46 | 6,6,6,6,6,5,6,5 | 0.0 s |

Reading: `p=3`: ordinary `3+4` (twisted Steinberg + principal series), which mod 3 becomes `2 + 2 + 3`; the 3-dimensional top factor of the certified chain is isomorphic to `St⊗det` (**COMPUTED**: `cert_st.find_phi` produced an intertwiner on the diagonal block and verified `σ_gΦ=Φρ_g` on all generators; not stored as a certificate file) — consistent with the ordinary side, since `sgn∘det ≡ det (mod 3)`. `p=5`, `ℓ=241`: two factors of dimension 5 and six of dimension 6 — consistent with the Julia classification (2 twisted Steinberg of degree 5; principal series of degree 6, five distinct, one with multiplicity 2 ⇒ six factors); **identification and multiplicities are not certified** (T9). `ℓ=73, 241` were chosen `≡ 1` modulo the group exponent and coprime to `|G|` so that no field extension is needed; "ordinary" here means reduction mod a large prime, which is a statement about `M⊗𝔽_ℓ`, **not** about `M⊗ℚ` (the `ℚ` statement for `p=3` is §4.4).

### 4.3 Steinberg characterisation for `p=2` (`steinberg.py`, `cert_st.py`)

*Definition used (T6).* `St_ℓ := 𝔽_ℓ[G]·e ⊂ 𝔽_ℓ[Flags(𝔽_p^r)]`, `e = Σ_{w∈S_r} sgn(w)[⟨e_{w1}⟩<⟨e_{w1},e_{w2}⟩<…]`. **READ** (arXiv:2605.06499, Def. 2.4–2.5, Thm 2.6 citing Solomon–Tits): the Steinberg module is `H̃_{n−2}` of the Tits building, a wedge of spheres of dimension `n−2`, generated by apartment classes, and the apartment cycle is that alternating sum of complete flags. (I did not read a source for the *dimension* `p^{r(r-1)/2}`; it is checked in each instance: `St.d == Q.d == p^{r(r-1)/2}` is asserted.)

*Certificate.* `Φ`, an invertible matrix over `𝔽₂` with `σ_g Φ = Φ ρ_g` for all generators (`σ_g` = action on `St₂` in the basis obtained by spinning `e`), and a vector `u` whose orbit under `U=⟨E_{i,i+1}(1)⟩` (order `2^{r(r-1)/2}`, all upper unitriangular) spans `M⊗𝔽₂`; hence `M⊗𝔽₂ ≅ St₂` and `M|_U` is the regular module (|orbit|=dim=|U|).

| `(p,r,n)` | `d` | `|U|` | flags | check |
|---|---|---|---|---|
| (2,2,2) | 2 | 2 | 3 | 0.0 s |
| (2,3,3) | 8 | 8 | 21 | 0.0 s |
| (2,4,4) | 64 | 64 | 315 | 2.7 s |

**Which external fact closes the argument?** None, in this route: the isomorphism is explicit and verified, and `St` is *defined* (T6). The brief's sentence "the Steinberg module is the unique simple module of dimension `|G|_p`" I could **not** locate in a source I read, and it is **false as stated for `GL_r(𝔽_p)` with `p>2`**: `St⊗χ(det)` is simple of the same dimension. **COMPUTED + partly kernel-checked** (an exhibition, not a reference; the earlier label "PROVED" over-stated the trace computation, which is a Python run): for `(p,r,n)=(3,2,3)` and `(3,3,4)` the module `M⊗𝔽₃` is simple of dimension `|G|_3` (Norton-certified for `(3,2,3)`), yet traces distinguish it from `St`: `scripts/modcert/trace_distinguish.py` finds `g` with `det g=2` and `tr_M(g)=2≠1=tr_St(g)` (3,2,3) — traces are isomorphism invariants — and `tr_M = det·tr_St` on all 40 sampled elements, consistent with `M≅St⊗det`, which the certificate `certSt_p3_r2_n3_l3` (and `certSt_p3_r3_n4_l3`, `d=27`, `|U|=27`, 4.0 s) proves with twist exponent `j=1`. (The second `COMPUTED`: the trace test samples 40 random words; a single witness is a proof of non-isomorphism, the sample count is just reporting.) For `p=2`, `det≡1` so there is no twist, and uniqueness in dimension `|G|_2` is not needed.

*Not certified:* `M = M⊗𝔽₂` itself (T7). `B_n(𝔽₂^n)` being elementary abelian rests on the Smith form (own code, `intlin.py`, and Julia/GAP). An exponent-2 certificate (`2e_j ∈ rowspan R`) would close it; I did not produce it.

### 4.4 Ordinary character certificate, `p=3`, `r=n=2` (`chars.py`) — item 5 of the brief

*No character table is looked up.* From the group `GL_2(𝔽₃)` (48 elements, 8 classes, enumerated) the code computes, in exact rational arithmetic: `χ_M(g)=tr` of `g` on `M⊗ℚ` (7-dimensional, computed with `QuotientModule(bn, None)`, i.e. over `ℚ`); `π(g)=` number of fixed lines; `ψ₁=sgn(det)·(π−1)` ("twisted Steinberg", degree 3); `ψ₂(g)=(1/|B|)Σ_{x: x⁻¹gx∈B} sgn(d')` (induced `Ind_B^G(1⊗sgn)`, degree 4). **MEASURED** (`python3 -m scripts.modcert.chars`):
`⟨ψ₁,ψ₁⟩=⟨ψ₂,ψ₂⟩=1`, `⟨ψ₁,ψ₂⟩=0`, `⟨sgn∘det·π, sgn∘det⟩=1` (so `ψ₁+sgn∘det` is a genuine character containing `sgn∘det` once, hence `ψ₁` is a genuine irreducible character), `χ_M=ψ₁+ψ₂` **on all 48 elements**, `⟨χ_M,χ_M⟩=2`, class sizes `12,6,6,6,8,8,1,1` (sum 48), central element `−I`: `χ_M=3−4=−1`. The same equality **fails** for the untwisted `α=1` (negative control in `test_wrong_twist_is_rejected`).
Hence `B_2(𝔽₃²)⊗ℂ ≅ (St⊗sgn∘det) ⊕ Ind_B^G(1⊗sgn)` — exactly the Julia statement ("odd χ", degree 3 + degree 4), now with the odd twist pinned down. Uses T8 (textbook facts). For `p=5` I did **not** do the corresponding classification (the principal series need complex character values); only the `ℓ=241` dimension pattern above.

### 4.5 Lean (Tier 2 and Tier 3)

| file | content | status |
|---|---|---|
| `Modular/Action.lean` | `actionMap`, `actionMap_mul`, `actionMap_one`, `actionEquiv` (Certificate A soundness) | PROVED |
| `Modular/Perm.lean` | `permMat`, `certA_of_perm`, `permMat_mul_permMat`, `permMat_map_mul` (linear-size Certificate A) | PROVED |
| `Modular/Chain.lean` | `colSpan_invariant` (`ρB=BX ⇒` stable), `chainSub`, `chainSub_invariant`, `finrank_chainSub`, `finrank_chainSub_succ`, `finrank_chainSub_top` (dimensions add up) | PROVED |
| `Modular/Reduction.lean` | `reductionEquiv : Kⁿ ⧸ rowSpanK Rk ≃ₗ K^d`, `reductionEquiv_equivariant` | PROVED |
| `Modular/Norton.lean` | `norton`, `norton_adjoin`, `stable_of_mem_adjoin`: **Norton's criterion over any field** | PROVED (Tier 3) |
| `Modular/Data/P2R2N2L2.lean` | `(p,r,n,ℓ)=(2,2,2,2)`: Cert A (`aut0, aut1`), reduction, chain `dims` | kernel-checked, 6 s |
| `Modular/Data/P3R2N2L3.lean` | `(3,2,2,3)`: Cert A for 3 generators (`aut0..aut2`), reduction (`act k`), chain `2+2+3` (`dims`, `invariant k`) | kernel-checked, 35 s |
| `Modular/Data/P2R3N3L2.lean` | `(2,3,3,2)` reduction + chain, no Cert A | compiles with `lake env lean` (66 s, 11.7 GB RSS incl. ≈7 GB mapped Mathlib) — **not imported by the root** (too heavy to leave in the default build) |
| `Modular/Audit.lean` | `#print axioms` of 13 declarations | all `[propext, Classical.choice, Quot.sound]` |

**MEASURED:** whole project `lake build`: `Build completed successfully (9095 jobs)`, `wall=393.6s peakRSS=8.80 GB`; after adding Norton: incremental 27 s. `grep` for `sorry|native_decide|^axiom` in `SNFCert/Modular`: empty. I added only one line to `SNFCert.lean` (`import SNFCert.Modular.All`) and `__pycache__/` to `.gitignore`. No existing statement was changed. `REVIEW:` docstrings: `actionEquiv`, `chainSub`, `reductionEquiv`, `norton`.

What Lean does **not** prove for the instances: that Python's `R` is the relation matrix of `B_n(𝔽_p^r)` (T1/T4); that the chain's factors are irreducible (Norton is not applied to the 3- or 2-dimensional blocks in Lean); that the generators generate `GL_2(𝔽_p)` (Python checks this by BFS; the Lean files do not mention it). `reductionEquiv_equivariant` is proved in general and its hypothesis `P·Q = Q·A` is kernel-checked per generator (`act k`), but the data files do not instantiate the conclusion.

## 5. Literature and orientation

**Mathlib (checked by `ls`/`grep` on `.lake/packages/mathlib/Mathlib`):** `RepresentationTheory/{Maschke, Irreducible, Character, Induced, Semisimple, FDRep, Intertwining, Rep/*, Homological/*}.lean`. Relevant names: `Representation.IsIrreducible`, `isSimpleModule_iff_irreducible_ofModule`, `IntertwiningMap.bijective_or_eq_zero` (Schur), `Representation.character`, `char_orthonormal` (two versions: for `Representation` and for `FDRep`), `Representation.ind`/`indFunctor`/`indResAdjunction`, `MonoidAlgebra.Submodule.exists_isCompl` + `IsSemisimpleModule k[G] V` (Maschke; needs `|G|` invertible), `IsSemisimpleRepresentation`. **Absent** (grep for `brauer character|decomposition matrix|steinberg|projective cover|MeatAxe|norton` over all of `Mathlib/`): Brauer characters, decomposition matrices, the Steinberg module, projective covers, Norton/MeatAxe. `Algebra/BrauerGroup/Defs.lean` is the Brauer group of a field (unrelated). This session adds `SNFCert/Modular/Norton.lean` (a first Norton criterion).

**Sources I actually read in this session:** (a) Tschinkel–Yang–Zhang arXiv:2112.12801 — abstract + PDF text, §3 (`B_n`), §4 (`BC_n`, relations (O),(C),(V),(B2),(4.1),(4.2)), §5 start ((B2′),(5.1),(5.2)), §6.1 (formula (6.1), Problem 6.1); (b) the student's `docs/paper_notes/07_modulo_GL.md`; (c) Julia `bc/REPORT.md` and `bc/BurnsideC.jl` (`bn_quotient`, `char_perm`) at `055d1b5`; (d) arXiv:2605.06499 (U. Pal), Def. 2.4–2.5 and Thm 2.6 only, for the definition of the Steinberg module.
**I found and read no source for:** the modular representation theory of `GL_n(𝔽_q)` in defining characteristic, or the MeatAxe/Norton criterion (an arXiv API search returned nothing relevant). The following are **from memory, not read, to be verified before citing**: R. Steinberg, *Prime power representations of finite linear groups II* (Canad. J. Math. 9, 1957); J. Humphreys, *Modular Representations of Finite Groups of Lie Type* (LMS Lecture Notes 326, 2006); R. Parker, *The Meat-Axe* (1984) and D. Holt–S. Rees, *Testing modules for irreducibility* (J. Austral. Math. Soc. 1994) for Norton's criterion; D. Benson, *Representations and Cohomology I*. The proof of Norton's criterion given above is my own and is machine-checked (Lean), so it does not depend on those references.

## 6. Research questions (all CONJECTURE; evidence = `data/modcert/evidence_table.txt`, COMPUTED)

Table (`d = dim_{𝔽_p} B_n/pB_n`; "divisible" = `p^{r(r-1)/2} | d`, necessary for projectivity over `𝔽_p[GL_r(𝔽_p)]`; "U-free" = restriction to the Sylow `U` is free, test by the rank of the norm element):

| `(p,r,n)` | `B_n(𝔽_p^r)` | `d` | divisible | U-free |
|---|---|---|---|---|
| (2,2,2) / (2,3,3) / (2,4,4) | `(ℤ/2)^{2,8,64}` | 2, 8, 64 | yes | **yes** (1 free summand) |
| (2,2,3),(2,2,4),(2,3,4),(2,3,5) | 0 | 0 | – | – |
| (3,2,2) | `ℤ⁷` | 7 | no | no (2 free summands of 7) |
| (3,2,3) | `ℤ³` | 3 | yes | **yes** |
| (3,2,4),(3,2,5) | 0 | 0 | – | – |
| (3,3,3) | `ℤ⁶⁶` | 66 | no | no |
| (3,3,4) | `ℤ²⁷` | 27 | yes | **yes** |
| (5,2,2) | `(ℤ/5)²×ℤ⁴⁶` | 48 | no | no |
| (5,2,3) | `(ℤ/2)¹⁸×ℤ²²` | 22 | no | no |
| (5,2,4) | `(ℤ/2)⁶` | **0** (no 5-part) | – | – |
| (5,2,5) | 0 | 0 | – | – |
| (7,2,2) / (7,2,3) | `(ℤ/14)³×ℤ¹⁵⁹` / `(ℤ/2)⁷³(ℤ/4)¹⁶ℤ⁸⁷` | 162 / 87 | no | no |

**Q1 (Steinberg at the top).** *CONJECTURE:* for `p∈{2,3}` and every `r`, with `n_top = r+p−2`, `B_{n_top}(𝔽_p^r)⊗𝔽_p ≅ St⊗det^{p−2}` and `B_n=0` for `n>n_top`. Evidence: `p=2`, `r=2,3,4` (certified), `p=3`, `r=2,3` (certified twist `det¹`); `B_n=0` for `n>n_top` computed for `(2,2),(2,3),(3,2)` only. **Fails for `p=5`** (`r=2`): `B_4(𝔽₅²)=(ℤ/2)⁶` has no 5-part and `B_3` has `d=22` not divisible by 5; so the right general statement must involve something else (the Julia notes' observation that the `p=11,17` twisted-Steinberg multiplicities differ also suggests `p`-dependence beyond `p≤3`).
**Q2 (projectivity).** *READ (textbook fact not re-read by me; nothing about it is checked in Lean) + COMPUTED where the data is a dimension obstruction:* a projective `𝔽_pG`-module has dimension divisible by `|G|_p` (T8-type), so `B_n(𝔽_p^r)⊗𝔽_p` is **not** projective in all "no" rows above. *CONJECTURE:* it is projective exactly in the Steinberg-type cases of Q1 (these are U-free; U-freeness of the restriction to a Sylow `p`-subgroup is equivalent to projectivity — textbook, not re-read).
**Q3 (Loewy structure / extensions).** For `p=3`, `r=n=2`: `M⊗𝔽₃` has factors `2,2,3` (certified chain). Which order/Loewy length does `M` have, is the `St` factor a submodule, a quotient or in the middle? The certificate fixes one chain only; computing the radical/socle series by the same machinery is the natural next step.
**Q4 (multiplicity of Steinberg-type constituents as a function of `(p,r,n)`).** Data so far: composition-factor dimensions for `p=3` (`2,2,3` mod 3; `3,4` mod 73) and `p=5` (`6,6,6,6,6,5,6,5` mod 241); `p=7` (`ℓ=7,2`, dimension 162) was not run, it is within reach of this code.

## 7. What I did not do / could not verify

* **Not done:** `n=5` for `r=4` (376 992 tuples at `p=2`); `p≥7` modular composition series (code would run; not run); exponent-2 certificate for `p=2` (T7); identification of factors up to isomorphism / multiplicities (T9); Brauer characters; the `p=5` ordinary classification into twisted-Steinberg/principal series (only dimensions); non-splitting of the `(ℤ/5)²` extension (Julia claim, not reproduced); Lean instance of Norton on a matrix; Lean statement that the Python `R` equals an abstractly defined `B_n(𝔽_p^r)`.
* **Obstacle for Norton in Lean on matrices (Tier 3 part 2).** Needed glue, each routine but not done: (i) `ρ_i := (S_i).mulVecLin`, `a := SLP value`, and `a ∈ Algebra.adjoin` (induction over the SLP); (ii) `ker a = K∙v` — over `ZMod 2` with `d=8` this is a `decide` over the 256 vectors; (iii) the dual statements: `Module.Dual K (Fin d → K)` versus `Matrix.transpose` — identify `a.dualMap` with `aᵀ` via `Matrix.dotProduct` pairing; (iv) the two "spin" hypotheses as kernel-checkable data (a list of `d` vectors obtained by applying generators, plus an invertible matrix). I estimate 150–250 lines; the abstract theorem was the part that needed an idea.
* **Julia-repo files I did not open:** `gl_action*.jl`, `gl_classify_*.jl`, `gl_steinberg_check.jl`, the `*_certificates.txt` files, `gl_module_notes.md`. I validated against `REPORT.md` and `BurnsideC.jl` only, and re-derived everything independently in Python, so the SNF certificates in `gl_action*_certificates.txt` were **not** consumed (the cloud has no Julia anyway).
* The "dimension 2 ⇒ irreducible" etc. facts are *consequences* of certificates, not inputs.
* Run-to-run randomness: all searches use fixed seeds; certificates are deterministic, but a different seed gives different `T`.

## 8. Reproduce

```bash
python3 -m unittest scripts.modcert.tests.test_validate_bn scripts.modcert.tests.test_cert_a scripts.modcert.tests.test_cert_b_st_chars   # 31 tests, ≈ 8 s
python3 -m scripts.modcert.make_data      # untrusted producers -> data/modcert/*.txt (≈ 10 s)
python3 -m scripts.modcert.check_all      # trusted re-check of all 20 certificate files (≈ 12 s); log: data/modcert/CHECK_LOG.txt
python3 -m scripts.modcert.chars          # p = 3 character certificate
python3 -m scripts.modcert.trace_distinguish 3 3 4 3
python3 -m scripts.modcert.evidence       # evidence table (the (7,2,3) row takes ≈ 3 min)
python3 -m scripts.modcert.export_lean 3 2 2 3          # regenerate SNFCert/Modular/Data/P3R2N2L3.lean (also: 2 2 2 2 ; 2 3 3 2 --no-certA)
lake build                                # full project, one build at a time (≈ 7 min, 8.8 GB)
```

Files: `scripts/modcert/{bn,intlin,fplin,modules,slp,norton,produce,cert_a,cert_b,steinberg,cert_st,chars,trace_distinguish,evidence,export_lean,make_data,check_all}.py`, tests in `scripts/modcert/tests/`, data in `data/modcert/`, Lean in `SNFCert/Modular/`.
