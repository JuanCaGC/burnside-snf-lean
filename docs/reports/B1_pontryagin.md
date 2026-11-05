# B1 — Pontryagin duality for `Sym.gen` (branch `claude/b1-pontryagin-70b173`)

Labels: **PROVED** = `lake env lean` green on the file, no `sorry`, `#print axioms` = `propext, Classical.choice, Quot.sound`
(printed at the end of the file). **READ** = checked against sources by reading only. **NOT DONE** = not attempted.
Written by Claude (AI-assisted); statements marked `REVIEW:` in the file are for the student to read.

## What was closed
R7's `Sym.gen` (`Thm52Sym.lean`) says: *the common kernel of `β` in `H` is trivial*. The paper (arXiv:2112.12801 §4, p. 5) says
*`β` generates `H^∨`*. R7's docstring claimed the equivalence; it is now a Lean theorem. File: `SNFCert/Roadmap/Pontryagin.lean`
(≈300 lines incl. example and audit; core proof ≈ 90 lines). Lib: `SNFCertScale` (glob `SNFCert.Roadmap.+`), imported in the root.
`Thm52Sym.lean` is untouched.

| item | Lean name | status |
|---|---|---|
| `|Hom(H, Circle)| = |H|`, `H` finite commutative | `natCard_hom_circle` | PROVED |
| characters separate points | `exists_hom_circle_ne_one` | PROVED |
| double duality `H ≃ Hom(Hom(H,Circle),Circle)` (surjectivity of evaluation) | `exists_eval_eq` | PROVED |
| **generic**: `(∀ x, (∀ f ∈ S, f x = 1) → x = 1) ↔ Subgroup.closure S = ⊤` for `S : Set (H →* Circle)` | `commonKernel_trivial_iff_closure_eq_top` | PROVED |
| **R7 form**: same for `H : Subgroup G`, `β : Multiset (G → Circle)`, `hβ : ∀ b ∈ β, IsChr H b`, `[Finite H]`, `H` commutative | `gen_iff_closure_eq_top` (`charSet H β hβ` = restrictions as homs) | PROVED |
| for a `Sym`: `H` commutative, `β` generates the dual, and conversely | `Sym.comm`, `Sym.generates`, `Sym.gen_of_generates` | PROVED |
| `ZMod 4` example: `χ_i` (χ(1)=i) has trivial common kernel and generates; `χ_{-1}` (kernel `{0,2}`) has neither property | `chiI_gen`, `chiNeg_not_gen`, and a duality-free check `chiI_not_mem_closure_chiNeg` | PROVED |

## Method
Statement for `H : Type*` with `[CommGroup H] [Finite H]`, characters `H →* Circle` (a `CommGroup` under pointwise product).
The only Mathlib input is the `AddChar` duality (`AddChar.card_eq`, `AddChar.exists_apply_ne_zero`) transported through
`AddChar.circleEquivComplex` and `AddChar.toMonoidHomEquiv` (`homEquivAddChar`). Easy direction: `{f | f x = 1} = ker (ev x)` is a
subgroup containing `S`, hence everything if `⟨S⟩ = ⊤`, so `x = 1` by separation. Hard direction: if `Γ = ⟨S⟩ ≠ ⊤`, a nontrivial
character of the finite group `E/Γ` gives `ψ : E →* Circle` with `ψ|_Γ = 1`, `ψ ≠ 1`; evaluation `H → Hom(E, Circle)` is injective
between sets of the same cardinality (`natCard_hom_circle` twice), so `ψ = ev x`, and `x ≠ 1` is killed by `S`. (Counting, not
annihilator-cardinality lemmas; Mathlib has none for this.)

## Scope and caveats (honest)
* `Finite H` is a hypothesis (`Sym` does not assume `G` finite). Commutativity of `H` is derived for symbols from `H ≤ Y ≤ Z_G(H)` (`Sym.comm`);
  `gen_iff_closure_eq_top` takes it as a hypothesis `hcomm` and builds a local `CommGroup` instance.
* "Generates" is generation as a *group* (`Subgroup.closure`); only the underlying set of the multiset `β` matters.
* The bridge `H^∨ = Hom(H, ℂ^×) = Hom(H, Circle)` is by values of characters of a finite group lying on the unit circle; READ, not a separate theorem.
* NOT DONE: the same statement for `GTab.generates` over `ZMod D`-valued characters of `BCModel` (that is B3); no concrete `Sym` (e.g. for `S₃`) was
  instantiated with `Sym.generates` (B2). The ZMod 4 example is for the generic form, not through `charSet`.
* Build notes: the example's first version hung (`norm_num`/`decide` on the `chiNeg` witness); replaced by explicit `rw` chain. The worktree had no
  `.lake`; I cloned `.lake/packages` and `config` from the main checkout with `cp -Rc` (APFS copy-on-write) to build.

## CI (`bash scripts/ci.sh`)
* Before merging master (b30d52f, L6): lake build 1812 s (machine loaded by other sessions), forbidden tokens, axioms gate (146 declarations, all standard axioms), python suites, layer check: **ALL GATES PASSED**.
* After merging master into the branch (merge commit 0881066; only `NOTES.md` conflicted, both sections kept): lake build 50 s (incremental), forbidden tokens, axioms gate 7 s, python suites 15 s, layer check: **ALL GATES PASSED**.
