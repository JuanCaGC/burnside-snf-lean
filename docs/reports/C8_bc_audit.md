# C8 — independent audit of the Lean definition of `BC_n(G)` (red team, third implementation)

Branch `claude/hopeful-hawking-p0em4m`. Auditor: a Claude session that did **not** write the audited code
(AI-assisted audit: the student must be able to re-run the commands below and explain each finding).
Audited: `SNFCert/BC/{Group,Char,Model,Groups,GroupsS4C2S3,Export,Dump,Tests,BC2S3}.lean`, `SNFCert/Presentation.lean`,
the spec `docs/spec/bc_definition.md` and `docs/reports/C2_bc_model.md`.
**No definition or theorem statement was changed.** Added: `scripts/audit_bc_py.py`, `scripts/audit_compare_lean.py`,
`scripts/run_c8_audit.sh`, `SNFCert/BC/AuditC8.lean` (+ the root import line `import SNFCert.BC.AuditC8`), `SNFCert/BC/AuditC8Main.lean`
(driver, not imported by the root, like `Dump.lean`), this report.

**Procedure followed (independence).** Steps 1–2 of the brief were done in this order: (i) read `CLAUDE.md`, the brief and spec §1–§3 only;
(ii) wrote `scripts/audit_bc_py.py` from spec §1 alone and ran it against the spec table and `certs/oracle/*.txt`; (iii) *only then* ran the
Lean dump (black-box) and compared; (iv) only after that read `SNFCert/BC/*.lean`, `Presentation.lean` and `C2_bc_model.md`
(the brief lists them as "read first"; I deferred them on purpose). I never opened the Julia source `bc_direct`. The C5 audit was skimmed
for style only.
**Not possible:** reading the paper itself. `curl https://arxiv.org/pdf/2112.12801` through the cloud proxy returned
`CONNECT tunnel failed, response 403` (host not allowed in this environment's network policy), and I did not try to get around it. So
everything below checks *the spec* against two other implementations, **not the spec against the paper** (see §6).

## 0. Verdict

* **The Lean model is the group the spec §1 describes**, as far as three independent implementations can tell. No disagreement was found
  between my Python code, the Lean model and (where oracle files exist) the Julia oracle:
  * **symbol sets**: equal as sets, and no repeated symbol, for 19 labelled (group, n) configurations (Lean's printer needs permutation labels), incl. all five oracle files; plus 2 more (C₄, D₅ re-ordered) compared by size and cokernel only;
  * **row lattices** (canonical Hermite normal form of the whole relation matrix after matching columns by symbol — much stronger than
    comparing cokernels): equal for the same 19 configurations (S₃ n=2,3; C₃ n=2; S₄ n=2,3; C₂×S₃ n=2,3; C₃×C₃ n=2,3; C₂×C₄ n=2,3, and
    re-orderings, see §3);
  * **cokernels**: all 8 rows of the spec table reproduced from scratch (Python): `ℤ, 0, ℤ, ℤ/2, 0, (ℤ/2)², (ℤ/2)³, (ℤ/2)⁵×ℤ/4`.
* **Weakness of the *tests* (not a bug found): the `Θ₂` term (paper (4.2)) is invisible to every cokernel in the spec table and to
  most row-lattice comparisons.** `BC′_n` (no `Θ₂`) has the *same abstract group* as `BC_n` in all 24 (group, n) pairs I computed, and
  the *same row lattice* for S₃, D₅, S₄ (n=2,3), C₂×S₃ n=3. Only three Lean-feasible cases test it (C₂×S₃ n=2, C₃×C₃ n=2, C₂×C₄ n=2),
  and a **wrong sign of `Θ₂`** is detected only by the last two (which have no Julia oracle). See F1 — the most important finding.
* No soundness issue: `BC2_S3` depends on `propext, Classical.choice, Quot.sound` only (`lake build SNFCert.BC.BC2S3`), no `sorry`/`native_decide`/`axiom`
  in `SNFCert/BC` (grep, §7).

## 1. Commands (everything is reproducible with `bash scripts/run_c8_audit.sh all`, ≈ 15 min, one Lean process at a time)

```bash
bash scripts/cloud_bootstrap.sh                                  # step 0 (OK, Lean 4.35.0)
python3 -I scripts/audit_bc_py.py groupfacts                     # step 4 (d)(e)(f)
python3 -I scripts/audit_bc_py.py table                          # step 1: spec table + oracle files
python3 -I scripts/audit_bc_py.py sensitivity                    # step 3
python3 -I scripts/audit_bc_py.py sensitivity-extra
python3 -I scripts/audit_bc_py.py theta                          # does Θ₂ change the row lattice?
python3 -I scripts/audit_bc_py.py thetacond                      # step 4 (c), Python side
python3 -I scripts/audit_bc_py.py mutants                        # wrong versions of Θ₂/β₁/β₂
python3 -I scripts/audit_bc_py.py cyclic                         # informational (F6)
lake build SNFCert.BC.AuditC8 SNFCert.BC.Export SNFCert.BC.GroupsS4C2S3 SNFCert.BC.BC2S3
lake env lean --run SNFCert/BC/AuditC8Main.lean GROUP n facts|range|tab|symbols|matrix   # Lean side, one process at a time
python3 -I scripts/audit_compare_lean.py S3:2 S3:3 C3:2 S4:2 C2xS3:2 …                    # step 2 + attack (a)
python3 -I scripts/audit_compare_lean.py tab S3 S3a S3b C3 S4 … C2xS3 …                    # attack (g)
bash scripts/run_symbol_tests.sh                                  # C2's oracle diff, for completeness
```
Raw log of the full run: `docs/reports/C8_audit_run.log`.

## 2. Step 1 — the independent Python implementation (`scripts/audit_bc_py.py`, standard library only)

Brute force and deliberately naive: permutation groups as sets of tuples; subgroups by "add one element to a known subgroup until stable"
(cross-checked by "all subgroups generated by ≤ 3 (4 for |G|≤12) elements"); characters = homomorphisms `H → ℤ/D` found by values on a
generating set + BFS, and cross-checked by brute force over *all* functions `H → ℤ/D` for every abelian `H` (≤ 6 elements); relations (C) for
**all** `g`, (V), (B2) with `Θ₂`, read literally from spec §1 (position pairs `i<j`, both `δ` cases, `H̄ = ker δ`); row lattice by an
own HNF (gcd row reduction, canonical), cokernel by an own Smith elimination (not `snf_py.py`). Whole run: < 1 s per group.

### 2.1 Spec table (`audit_bc_py.py table`)

| group | n | #sym (mine) | coker (mine) | spec | symbols vs `certs/oracle` |
|---|---|---|---|---|---|
| C₃ | 2 | 5 | ℤ | 5, ℤ ✓ | **identical** (as multisets of lines, text-for-text) |
| C₃ | 3 | 9 | 0 | 9, 0 ✓ | – |
| C₄ | 2 | 11 | ℤ | 11, ℤ ✓ | – |
| S₃ | 2 | 11 | ℤ/2 | 11, ℤ/2 ✓ | identical |
| S₃ | 3 | 18 | 0 | 18, 0 ✓ | identical |
| D₅ | 2 | 24 | (ℤ/2)² | 24, (ℤ/2)² ✓ | – |
| S₄ | 2 | 107 | (ℤ/2)³ | 107, (ℤ/2)³ ✓ | identical |
| C₂×S₃ | 2 | 68 | (ℤ/2)⁵×ℤ/4 | 68, (ℤ/2)⁵×ℤ/4 ✓ | identical (oracle's group = D₆ on the hexagon, `x ↦ ±x+k` mod 6) |

My output lines coincide *textually* with the oracle (same sorting of `H`, `Y`, characters), so the oracle's conventions (value `k` = `ζ_D^k`,
`D` = exponent, `H`/`Y` as sorted 1-based image lists) are reproduced by someone who only read the spec.

### 2.2 Group facts (step 4 (d), (e), (f)) — `audit_bc_py.py groupfacts`, and Lean `AuditC8Main … facts`

| group | \|G\| | exponent `D` | #subgroups (two independent enumerations) | #abelian | `#H^∨ = \|H\|` for all abelian `H`, and = brute force |
|---|---|---|---|---|---|
| C₃ | 3 | 3 | 2 | 2 | yes |
| C₄ | 4 | 4 | 3 | 3 | yes |
| S₃ | 6 | 6 | 6 | 5 | yes |
| D₅ | 10 | 10 | 8 | 7 | yes |
| C₂×S₃ (= D₆) | 12 | 6 | 16 | 13 | yes |
| S₄ | 24 | 12 | 30 | 21 | yes |

These are also the textbook values (S₃: 6 subgroups; D₁₂ of order 12: 16; S₄: 30, of which 9 non-abelian: 4×S₃, 3×D₄, A₄, S₄ ⇒ 21 abelian;
D₁₀: 8). **The Lean model agrees on every number** (|G|, `D`, `subgroups.length`, #abelian, `charsCountOK`, `isGroupTable`), for all
re-orderings too: e.g. `S4: |G|=24 D=12 #subgroups=30 #abelian=21 charsCountOK=true isGroupTable=true` (attack (d), (e), (f); exponent `D`
of every group equal in Lean and Python).

## 3. Step 2 — Lean vs. Python: symbol sets and row lattices

`scripts/audit_compare_lean.py` runs the Lean model through `AuditC8Main.lean` (mode `symbols`, `matrix`), puts each symbol in a **canonical form**
(`H`, `Y` sorted by label, the character tables permuted together with `H`, β sorted), checks that the two symbol lists are equal as sets *and*
duplicate-free, relabels the columns of both relation matrices by that canonical order and compares the **HNF of the row lattices**
and the cokernels. (Lean's matrix has 26/50/163/542/… rows, mine 46/96/497/2092: Lean de-duplicates and drops zero rows, I do not — and the
lattices still agree. That is the evidence for deviation 3 below.)

| case | #symbols | symbol sets equal | HNF equal | coker (Lean = Python) |
|---|---|---|---|---|
| S₃ n=2 / n=3 | 11 / 18 | yes / yes | yes / yes | ℤ/2 / 0 |
| C₃ n=2 | 5 | yes | yes | ℤ |
| S₄ n=2 / n=3 | 107 / 205 | yes / yes | yes / yes | (ℤ/2)³ / 0 |
| C₂×S₃ n=2 / n=3 | 68 / 145 | yes / yes | yes / yes | (ℤ/2)⁵×ℤ/4 / 0 |
| **C₃×C₃** n=2 / n=3 (new, not in C2) | 64 / 200 | yes / yes | yes / yes | ℤ¹⁵ / ℤ³ |
| **C₂×C₄** n=2 / n=3 (new) | 68 / 185 | yes / yes | yes / yes | ℤ⁶×(ℤ/2)⁷ / (ℤ/2)³ |
| S₃a, S₃b (re-orderings, n=2,3), C₂×S₃a,b (n=2), S₄a,b (n=2) | as above | yes | yes | as above |
| C₄a, D₅a (re-ordered; no labels in Lean ⇒ only #symbols and coker) | 11 / 24 | – | – | ℤ / (ℤ/2)² |

(`C₃×C₃`, `C₂×C₄` are `Multiplicative (ZMod a × ZMod b)` enumerated in `AuditC8.lean`; they were added because they have non-cyclic abelian
subgroups with `H̄ ≠ 1`, i.e. the first groups where the `Θ₂` row *can* matter — see F1.)

## 4. Step 3 — sensitivity: does every ingredient matter? (`audit_bc_py.py sensitivity`, `sensitivity-extra`)

Entries show the cokernel when the ingredient is dropped; `= (X)` means *no change* (weak test).

| group | n | #sym | **full** | no (C) | (C) gens only | no (V) | (V) only for `b_i≠b_j` | no (4.1) | no (B2) `b_i≠b_j` case | **no Θ₂** (`BC′`) | no (B2) at all |
|---|---|---|---|---|---|---|---|---|---|---|---|
| C₃ | 2 | 5 | ℤ | = | = | ℤ² | = | ℤ³ | ℤ² | **=** | ℤ⁴ |
| C₃ | 3 | 9 | 0 | = | = | = | = | ℤ³ | ℤ² | **=** | ℤ⁶ |
| C₄ | 2 | 11 | ℤ | = | = | ℤ⁴ | ℤ³ | ℤ⁵ | ℤ⁴ | **=** | ℤ⁸ |
| C₄ | 3 | 22 | 0 | = | = | ℤ | ℤ | ℤ⁵ | ℤ² | **=** | ℤ¹² |
| S₃ | 2 | 11 | ℤ/2 | ℤ | = | ℤ² | ℤ×ℤ/2 | ℤ²×ℤ/2 | ℤ | **=** | ℤ³ |
| S₃ | 3 | 18 | 0 | = | = | ℤ | ℤ | ℤ²×ℤ/2 | ℤ | **=** | ℤ⁴ |
| D₅ | 2 | 24 | (ℤ/2)² | ℤ² | = | ℤ³ | ℤ×(ℤ/2)² | ℤ³×(ℤ/2)² | ℤ⁴ | **=** | ℤ⁷ |
| D₅ | 3 | 49 | 0 | = | = | ℤ | ℤ | ℤ³×(ℤ/2)² | ℤ⁴ | **=** | ℤ¹³ |
| S₄ | 2 | 107 | (ℤ/2)³ | ℤ⁷×(ℤ/2)⁸ | = | ℤ⁹ | ℤ⁷×ℤ/2 | ℤ⁹×(ℤ/2)³ | ℤ⁶ | **=** | ℤ¹⁵ |
| C₂×S₃ | 2 | 68 | (ℤ/2)⁵×ℤ/4 | ℤ⁴×(ℤ/2)⁷ | = | ℤ¹¹ | ℤ⁸×(ℤ/2)²×ℤ/4 | ℤ¹¹×(ℤ/2)⁵×ℤ/4 | ℤ¹⁰ | **=** | ℤ²¹ |

Extra groups (non-cyclic abelian subgroups present), same columns, abbreviated: C₂×C₂, C₃×C₃, C₂×C₄, D₄, Q₈, A₄, C₂³ at n=2,3 — **"no Θ₂" is `=` in
all 14 of 14 cases** as well; no (4.1), no (B2) and no (V) change the group in all of them except no (V) in C₃×C₃ n=3.

Summary over the 10 + 14 cases (`sensitivity` prints the counts):

| omission | changes the group | verdict |
|---|---|---|
| no (4.1), no (B2), (B2) `b_i≠b_j` case dropped | always | strong tests |
| no (V) | 22 of 24 (not for C₃ n=3, C₃×C₃ n=3) | good |
| (V) only for `b_i≠b_j` (values, not positions) | 8 of 10 and 12 of 14 | the oracle table pins the *positions* reading (F3) |
| no (C) | only when `G` is non-abelian (4 of 10 in the first table, 3 of 14 in the extra table: S₃, D₅, S₄, C₂×S₃, D₄, Q₈, A₄) | expected (conjugation is trivial on abelian groups); for S₃ n=3, D₅ n=3 it does **not** matter either (S₄ n=3 not run) |
| (C) only for generators of `G` | never | expected: (C) for `g,h` implies (C) for `gh` — this *proves* Julia's D2 choice harmless; not a weak test |
| **no Θ₂** | **never (0 of 24)** | **weak test, F1** |

**Row lattice versus cokernel for `Θ₂` (`audit_bc_py.py theta`).** Without `Θ₂` the lattice is *equal* for S₃ (n=2,3), D₅, S₄ (n=2,3), C₂×C₂, D₄, Q₈, A₄,
C₂³ and for C₂×S₃ n=3; it is *different* (but the cokernel still isomorphic) only for **C₂×S₃ n=2, C₃×C₃ n=2, C₂×C₄ n=2** (and C₂×C₆ n=2).

**Mutation test of `Θ₂` (`audit_bc_py.py mutants` and the n=3 extra run).** Wrong versions of the relations, compared with the correct row lattice:

| mutant | detected by the Lean-feasible groups? |
|---|---|
| `Θ₂` with sign `+` instead of `−` | **NOT detected** by S₃, D₅, S₄, C₂×S₃, D₄, Q₈, A₄, C₂×C₂ (n=2,3), *detected only* by C₃×C₃ n=2 and C₂×C₄ n=2 (row lattice differs, cokernel does **not**) |
| `Θ₂` restricted to `ker b_i` instead of `ker(b_i−b_j)` | detected by C₂×S₃ n=2, C₃×C₃ n=2, C₂×C₄ n=2 (lattice only); not by S₃, D₅, S₄, … |
| β₁ := `b_i+b_j` or β₂ := `b_j+b_i` (sign error) | the relation names a *non-symbol* (it would contain the zero character) in 10 of 11 groups: in Lean this is exactly the silent `colOf` hazard of F2 (term dropped, no error) |

## 5. Step 4 — targeted attacks on the Lean model

**(a) Order of `GroupEnum.els`.** `AuditC8.lean` builds `reorderEnum E σ h` (kernel-proved `Perm`, so a legitimate `GroupEnum`) and the orderings
reversed (`…a`) and a scrambled one (`…b`, e.g. `σ = [3,0,5,1,4,2]` for S₃, `i ↦ 5i+3 mod 24` for S₄, `[7,2,11,0,5,9,1,10,3,6,8,4]` for C₂×S₃);
D₅a/C₄a are `i ↦ 3i+4 mod 10` and `[2,0,3,1]`. Result (§3 table, last rows): **same symbol set, same cokernel, same row lattice up to relabelling**
(S₃a,b n=2,3; C₂×S₃a,b n=2; S₄a,b n=2), cokernel for C₄a, D₅a. The REVIEW remark "independent of the order, not proved" is therefore empirically true;
a proof would be a (known but tedious) relabelling argument — not needed for the statement of `BC2_S3`, which fixes `s3E`.

**(b) `colOf` out of range.** `AuditC8Main … range` evaluates `rowsInRangeOK` (all columns `< #symbols`) and checks that the symbol list has no duplicates
(duplicates would make `idxOf` return the first copy and leave a free column). Result: `rowsInRangeOK = true`, `distinct = true` for
S₃ n=2,3; C₃ n=2,3; C₄ n=2,3; D₅ n=2,3; C₂×S₃ n=2,3; S₄ n=2,3; C₃×C₃ n=2; C₂×C₄ n=2 (C2 had only S₃, C₃ in the kernel). In Python every relation that mentions a
non-symbol raises `KeyError`, and none does for the full definition on any of the 20+ groups/n tried. A mathematical reason: for a symbol `(H,Y,β)`
the terms are `(gHg⁻¹,gYg⁻¹,β^g)` (legal by transport of structure), `β₁,β₂` (entries `±δ ≠ 0`, same span as `β`), `β∖{b_j}` (still generates since `b_i=b_j`) and
`(H̄,Y,β|_{H̄})` (`H̄ ≤ H ≤ Y ≤ Z_G(H) ≤ Z_G(H̄)`, restriction `H^∨ → H̄^∨` onto, no zero entry by the side condition) — all legal, so *given a correct
enumeration* no lookup can fail. Still F2.

**(c) The (B2) side condition.** "some `b_k ∈ ⟨δ⟩`" (Lean, `Model.lean:128`) versus "`β|_{ker δ}` has a zero entry" (paper/spec): `thetaEquivOK` (Lean,
`Tests.lean:28`) is `true` for S₃ n=2,3; C₃ n=2,3; C₄ n=2,3; D₅ n=2,3; C₂×S₃ n=2,3; S₄ n=2,3 (C2 had only S₃, in the kernel). In Python the *relation
rows are literally identical lists* under both conditions for the 17 configurations of `audit_bc_py.py thetacond` (incl. C₃×C₃, C₂×C₄, C₂³, Q₈, A₄ at n=3).
Mathematical reason: `ker δ = ⟨δ⟩^⊥` and, by duality for finite abelian groups, `b|_{ker δ}=0 ⟺ b ∈ (⟨δ⟩^⊥)^⊥ = ⟨δ⟩`.

**(d) Subgroup enumeration completeness.** See §2.2: Lean `subgroups.length` / #abelian = Python's two independent enumerations = textbook values for all six groups
and for the re-orderings.

**(e) `#H^∨ = |H|`.** `charsCountOK` true for all six groups (Lean) and all abelian subgroups; Python the same and equal to brute force.

**(f) Exponent `D`.** Lean and Python agree: C₃ 3, C₄ 4, S₃ 6, D₅ 10, C₂×S₃ 6, S₄ 12 (C₃×C₃ 3, C₂×C₄ 4).

**(g) The `C₂×S₃` labelling claim.** `audit_compare_lean.py tab …`: Lean's multiplication table of `c2s3E` (and of the two re-orderings), as printed by
`AuditC8Main … tab`, equals, entry by entry, the composition table of the 12 labels `c2s3Labels` as permutations of `{1..6}`, and the set of labels is
exactly the group `{x ↦ ±x+k mod 6}` of my Python code (which is the group of the oracle files: my symbols for it equal the oracle's text-for-text, §2.1).
Same check passes for S₃, S₄, C₃, C₃×C₃, C₂×C₄ and their re-orderings (labels = elements of the Python group, table = composition of labels); for C₄, D₅ (no labels in
Lean) the table has the right element orders and (non-)commutativity. So `c2s3_labels_hom` (`GroupsS4C2S3.lean`) is confirmed independently and the "C₂×S₃ in Lean = D₆ of the oracle"
claim holds.

## 6. Step 5 — the eight deviations of the C2 report; and the `REVIEW:` docstrings

| # | C2's deviation | harmless? | evidence |
|---|---|---|---|
| 1 | characters are `ℕ`-lists mod `D`, not `ZMod D` | **agree** | `isHom` (`Char.lean:76`) checks length, `< D`, additivity; `cneg` is `(D−x%D)%D`; `charsCountOK` and my brute-force comparison. |
| 2 | group enters via `GroupEnum` + table, order independence not proved | **agree**, with the empirical check of attack (a) | §3, §5(a); `GroupEnum.tab_spec` (`Group.lean:185`) is proved and I re-checked the tables (g). |
| 3 | `relationRows` normalises, drops zero rows and repeated rows | **agree** | Lean's rows (26, 50, 163, 542, …) are fewer than mine (46, 96, 497, 2092, …) and the HNFs are equal in all 19 labelled configurations. Zero rows span nothing, a repeated row adds nothing: no mathematical content. Not proved in Lean but not needed: `BC2_S3` is about the normalised rows by definition. |
| 4 | (B2) side condition as "`b_k∈⟨δ⟩`" | **agree** | §5(c): equivalence checked for all groups above (Lean: 14 configurations instead of C2's 2; Python: 17), plus the duality argument. |
| 5 | subgroup enumeration not proved complete | **agree** | §5(d). The loop is also visibly terminating: fuel `T.size`; round count needed ≤ `log₂|G|`. |
| 6 | `colOf` returns `#symbols` for a missing symbol | **harmless today, but a latent hole: F2** | §5(b). |
| 7 | `C₂×S₃` labels | **agree** | §5(g). |
| 8 | Python SNF producer | **agree** | untrusted by design (the kernel re-checks); I did not use it: my cokernels come from my own HNF+Smith; they agree with the values C2 reports from `snf_py.py` on the Lean matrices (§3, and the C2 report's table). Note that **only `BC₂(S₃)` is proved in Lean**; S₄ and C₂×S₃ are *not* kernel-certified (C2's Step E) — the Lean statement list should not suggest otherwise. |

**`REVIEW:` docstring vs code (all read line by line; "OK" = the code does what the docstring says).**

| location | verdict |
|---|---|
| `Group.lean:59–66` `GroupEnum` | OK (completeness+nodup are fields; "order-independence not proved" is true but §5(a)). |
| `Group.lean:73–76` `GroupEnum.tab` | OK: `idxOf (a*b)`; `tab_spec` proves it. |
| `Group.lean:103–105` `exponent` | OK (lcm of orders; matches Python). `order` has fuel `size` (enough). |
| `Group.lean:148–161` `subgroups` | OK. The claim "at most `size` rounds" is fine (it needs ≤ log₂ \|G\|); the fixpoint test `S'.length == S.length` is sound because `joinStep` keeps all of `S`. |
| `Group.lean:163–174` `isAbelian`, `cent`, `ysOf` | OK. |
| `Char.lean:23` `Chr.val` | OK; note it returns `0` *silently* for `x ∉ H` (default of `getD`) — never triggered (b). |
| `Char.lean:76–93` `isHom`, `chars` | OK. "sorted lexicographically (trivial first)": `sortBy lexLt` on `ℕ`-lists, so yes. |
| `Model.lean:21–27` `Sym` | OK, but the *sortedness of `β`* is an invariant maintained by every constructor (`sortBy lexLt` in `relC`, `relB2`; `eraseAt` of a sorted list), not enforced by the type. A symbol with unsorted `β` would be a different list ⇒ out of range. Covered by (b). |
| `Model.lean:54–57` `generates` | OK (`charSpan` with `H.length` rounds spans a group of ≤ `|H|` elements). |
| `Model.lean:59–66` `symbolsOfH`, `68–78` `symbols` | OK. **Docstring typo (Low):** line 70 writes `H != [1]`; the code (line 78) is `H != [T.one]`. The identity is *not* index 1 (e.g. `s3els[0] = 1`), so the docstring literally read would be wrong. |
| `Model.lean:85–93` `relC` | OK: `conjSub g` = sorted `{g h g⁻¹}`, `conjChr g H b h' = b(g⁻¹ h' g)` (`Char.lean:96`: `T.conj (T.inv g) h'`). The direction is forced (the other one does not even produce a character of `gHg⁻¹`); attack (b) would catch it. |
| `Model.lean:95–101` `relV` | OK: `i<j` over positions, `cadd = czero`. This is the "positions, not values" reading, see F3. |
| `Model.lean:103–134` `relB2` | OK in all four clauses: `bi==bj` ↦ `eraseAt j`; `δ = bi−bj`, `s1 = β[i↦δ]`, `s2 = β[j↦bj−bi]`; side condition by `⟨δ⟩` (line 128); `Hbar = {x∈H | δ x = 0}` (line 130); `s3 = (Hbar, Y, β|Hbar)` with the same `Y` (131–133), coefficient `−1` (133). The role of `i<j` is immaterial: swapping `i,j` swaps `s1,s2` and `δ↦−δ`. |
| `Model.lean:136–142` `relationRows` | OK; the deduplication is in `dropTrivialRows` (`Presentation.lean:53`), see deviation 3. |
| `Model.lean:146–149` `BCModel` | OK, with the remark of F2 about `relMatrix` ignoring out-of-range columns. |
| `Presentation.lean` `relMatrix`, `dropTrivialRows` | OK; `relMatrix_eq_toMat` proved. |
| `BC2S3.lean:50–63` `BC2_S3` | OK: statement is about `BCModel 2 s3E` for the Mathlib group `Perm (Fin 3)`; `S3_rows_dense` ties the exported matrix to the computed rows. |

## 7. Findings, ranked

### F1 — MEDIUM (weak test, possible hidden error): nothing in the oracle table tests the `Θ₂` term
*Where:* `Model.lean:128–133` (`Θ₂`), `docs/spec/bc_definition.md:34–36` (`D4`), `Tests.lean` (no test).
*What:* in all 24 (group, n) pairs computed, `BC_n` and `BC′_n` (no `Θ₂`) are isomorphic. The Julia oracle can only be compared through the cokernel
or through the symbol list; both are blind to `Θ₂`. The *row-lattice* comparison of §3 sees `Θ₂` only for C₂×S₃ n=2 (and for C₃×C₃ / C₂×C₄ n=2, which I added; these have
no Julia oracle). A wrong *sign* of `Θ₂` is invisible for S₃, D₅, S₄ and C₂×S₃ (mutant table, §4), because there the `Θ₂` symbol is 2-torsion in the quotient. So
`Θ₂` is the one line of the definition whose correctness rests on a human reading of paper (4.2), not on a differential test.
*What I did:* Lean = Python on the lattice for C₃×C₃ n=2 and C₂×C₄ n=2 (sign and `ker δ` both discriminated there), so **Lean implements exactly the spec's `Θ₂`**; but both
are my/C2's reading of the same spec.
*Fix / next step (cheap):* (1) add the two Lean tests of §3 (e.g. `thetaEquivOK` and the HNF/`relationRows` count) for C₃×C₃ n=2 to `Tests.lean`
(`AuditC8.lean` already provides the group); (2) **ask the Julia side to dump `bc_direct`'s relation lattice (or at least `direct_symbols_C3xC3_n2.txt` and the rows) for C₃×C₃ and C₂×C₄,
`n=2`** — Julia imposes (C) only on generators but the lattice is the same; my expected HNF is reproducible with `audit_bc_py.py hnf C3xC3 2`; (3) the student checks (4.2) of the paper
by hand (§8).

### F2 — LOW/MEDIUM (latent hole, never triggered): `colOf` silently maps a missing symbol to column `#symbols`, and `relMatrix` ignores such columns
*Where:* `Model.lean:81` (`idxOf`), `Presentation.lean:33` (`relMatrix` with `Fin n` columns), `BC2S3.lean:21–24`.
*What:* if a relation ever mentioned a non-symbol, the term would vanish and the group would be too big by that relation, with no error. `rowsInRangeOK` rules it out only as a
*test* (`Tests.lean:41`, instantiated for S₃ n=2,3 and C₃ n=2 only); **`BC2_S3` does not use it**, and `S3_rows_dense` (`denseRows 11 S3rows = Data.A`) cannot reveal it either
(dense rows also have 11 columns). I verified in-range-ness for 14 configurations and gave a general argument (§5(b)), so the *statement* is fine today.
*Fix (optional):* add to `BC2S3.lean` `theorem S3_rows_inRange : rowsInRangeOK s3E.tab 2 = true` (already `s3_inRange2` in `Tests.lean:52`, just cite it next to `BC2_S3` and in the docstring), or make `colOf` return `Option`.

### F3 — LOW (spec ambiguity pinned only by the oracle): (V) applies to *positions* `i≠j`, so `(H,Y,(b,b)) = 0` whenever `2b = 0`
*Where:* `Model.lean:95–101`, spec §1 (V).
*What:* with `b` of order 2, (V) kills `(b,b)` and, via (4.1), the symbol `(b)`. If the paper meant "`b_i = −b_j` with `b_i ≠ b_j`" the groups change in 8 of 10 cases (sensitivity table,
column "(V) only for `b_i≠b_j`"). The oracle table of the spec decides in favour of positions (since Julia is the source of the table), but the table comes from Julia, not from the paper.
*Fix:* hand-check the wording of (V) in the paper (§8).

### F4 — LOW (docstring): `Model.lean:70` says `H != [1]`, the code (line 78) is `H != [T.one]` — the identity is not index 1.

### F5 — INFO (scope): only `BC₂(S₃) ≅ ℤ/2` is proved in Lean (Tier 1). S₄ and C₂×S₃ rely on the Python/Julia cokernels; my independent Python cokernels agree with them (§2.1), and the Lean model's matrices have
the same lattices (§3), so the *statements* `BC₂(S₄)≅(ℤ/2)³`, `BC₂(C₂×S₃)≅(ℤ/2)⁵×ℤ/4` are very likely true for the Lean model, but they are not certified in Lean.

### F6 — INFO (for the oral defence): torsion in `BC₂(C_p)`, computed by my code for cyclic groups of prime order
`audit_bc_py.py cyclic`, n=2: `p=3: ℤ`, `p=5: ℤ²`, `p=7: ℤ³×ℤ/2`, `p=11: ℤ⁶×ℤ/5`, `p=13: ℤ⁸×ℤ/7`; n=3: `0, 0, ℤ/2, ℤ×ℤ/5, ℤ²×ℤ/7`. I could not compare with the paper (no network): if the paper tabulates
cyclic groups, these are the numbers to look up (p=3,5 consistent with rank (p−1)/2; p≥7 torsion is, to me, a surprise worth a look). This does not indicate a bug (the same
reading of (V),(4.1),(B2) is what the oracle table uses), it is a cheap independent check for the student.

*Nothing else was found:* no disagreement between the three implementations, no mismatch between a `REVIEW:` docstring and its code other than F4.
Hard rules: `grep -rnE '\b(sorry|native_decide|axiom|unsafe|implemented_by|partial|opaque)\b|ofReduceBool' SNFCert/BC SNFCert/Presentation.lean` finds nothing;
`#print axioms SNFCert.BC.BC2_S3` = `[propext, Classical.choice, Quot.sound]`.

## 8. What a reader must still check against the paper by hand (no program can decide these)

1. **That spec §1 *is* the paper's §4 definition.** I had no access to arXiv:2112.12801. Concretely, to read in the paper:
   (a) symbols are triples `(H,Y,β)` with `H ≠ 1` abelian, `H ≤ Y ≤ Z_G(H)`, `β` a multiset of **1..n** non-trivial characters **generating** `H^∨` (not "exactly n", not "a basis");
   (b) relation (C): conjugation acts on `H`, on `Y` **and** on `β` by `b^g(h') = b(g⁻¹h'g)` (a left action; direction is forced but the *statement* "(C) for every `g`" is the paper's);
   (c) (V): "`b_i + b_j = 0` for two *different positions*" (F3);
   (d) (4.1): `b_i = b_j ⇒ (H,Y,β) = (H,Y,β∖b_j)` — the multiset with one copy deleted, same `H`, `Y`;
   (e) (B2)/(4.2): the signs and the *indices* of `β₁, β₂`, the definition `H̄ = ker(b_i−b_j)`, **the sign `−` in front of the `Θ₂` term** (F1: only C₃×C₃/C₂×C₄ distinguish it), that the `Θ₂` term
       keeps the same `Y`, and that the side condition is "`β|_{H̄}` has no zero entry";
   (f) that the paper's `BC_n` is the *direct* quotient of `SC_n` and not the Möbius-inverted presentation of Theorem 5.2 (the spec says "direct"); `BC′_n` differs from `BC_n` as a lattice for C₂×S₃ n=2, C₃×C₃ n=2, but not as an abstract group in any case I computed.
2. That **characters with values in `ℤ/D`, `D = exp(G)`** are enough: `Hom(H, ℂ^×) ≅ Hom(H, μ_D)` as `exp(H) | D` (the program checks `#H^∨ = |H|`; the *identification* is a one-line math fact).
3. That the **Julia oracle itself** (not only my code and C2's) implements the paper: all three implementations here share the same textual spec; agreement shows no *coding* error, not a *reading* error.
4. That `BC_n(G)` with **conjugation by all `g`** is what the paper's `G`-action means for subgroups `H`, `Y` that are conjugate but not equal (it is — (C) generated by generators is equivalent, §4 table — but that equivalence is mine, not Julia's).
5. **The oral-defence list (places to read, in order):** `Model.lean:113–134` (`relB2`), `Model.lean:85–101` (`relC`, `relV`), `Model.lean:54–78` (symbols), `Char.lean:76–93` (characters), `Group.lean:148–174` (subgroups, `Y`), `Group.lean:73–76`
   and `BC2S3.lean:50–63` (statement), then the Python `Model.rows` in `scripts/audit_bc_py.py` as an executable cross-check.

## 9. Time and honesty notes
* About 2 h wall-clock (builds ≈ 3 min, full Lean run ≈ 15 min).
* Things I did **not** do: read the paper (blocked), read the Julia source (forbidden by the brief), prove any new theorem in Lean, certify S₄/C₂×S₃ in Lean, test groups beyond order 24 or `n ≥ 4`.
* The only Lean evaluation mode used for S₄/C₂×S₃ is the interpreter (`lean --run`), not the kernel; this is fine for an *audit* (the data are not trusted) but means `rowsInRangeOK`/`thetaEquivOK` for those groups are not kernel theorems.
