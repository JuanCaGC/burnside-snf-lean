# R3 — Computational exploration of BC_n(G) beyond the paper's tables

Branch `claude/vibrant-knuth-mfgvrp` · task `tasks/R3_explore.md` · Python only, exact integer arithmetic.
Labels: **COMPUTED** (a program of this repo says so; command quoted) · **READ** (taken from a named source) · **PROVED** (a short argument is given here) ·
**CONJECTURE** (pattern in data, *not* proved). A computation that was too big is "not reached", never "zero".

## 0. Summary

1. **Tool.** `scripts/bc52.py` computes `BC_n(G)` from Theorem 5.2 in pure Python (groups from `scripts/bc_groups.py`; `|G|` up to 720; abelian `G` up to order 64).
2. **Validated before use** (`scripts/test_bc52.py --all`: 185 checks, 0 failures): it reproduces every value in the Julia repo's `validation_output.txt` that fits in Python (S₃…S₆, A₅, A₆, PSL₂(7), ASL₂(3), C₂×S₃ with its 4 summands, D_p up to p=101, He₃, He₅, …);
   and agrees with the **direct definition** (`audit_bc_py.py`) in **63 of 63** cases `(G,n)`, `|G| ≤ 24`, 37 group names beyond the spec table.
3. **Data.** `data/bc_table.csv`: 256 group names (a few are isomorphic duplicates, e.g. S3 = D3), `n = 1,2` for all, `n = 3` for 239, `n = 4` for 155, `n = 5` for 97 (the rest `not_reached`); `data/group_invariants.csv`.
4. **Conjecture 4.2** (the notes' reading: `H` = abelian subgroup of maximal order `a(G)`): the literal integral bound `cd ≤ log₂ a` fails **exactly** for the 8 groups with `a(G) ∈ {3,7}` (C₃, S₃, C₇, D₇, C₇⋊C₃, AGL(1,7), PSL₂(7), D₃) and for no other group in the table.
   The variant **`cd(G) ≤ ⌊log₂(a(G)+1)⌋`** has **no** violation among 256 groups (lower bounds) and is *attained* by 101 of the 122 groups whose cd is bracketed. The rational bound `cd_Q ≤ log₃ a + 1` has no violation and is attained by 98 of 155 groups (equality for C₃, C₉, C₃², C₂₇ … ). The reading "every maximal abelian H" is false (57 groups violate even the literal bound).
5. **Dihedral formula**: holds for all 28 primes 5 ≤ p ≤ 113; for **every** `n = 3..60`, `BC_2(D_n) = (ℤ/2)^{2[n even]} ⊕ ⊕_{d|n,d≥3}(B_2(ℤ/d)/(−1))^{τ(n/d)}`.
6. **Modular-curve patterns (CONJECTURES, numerical):** `rank B_2(ℤ/N) = g(X₁(N)) + c(N) − φ(N)/2 − δ(N)` for all `N = 5..130`; `rank B_2(ℤ/p)/Δ = g(X_Δ(p))` (+ a cusp term if −1 ∉ Δ) for every subgroup Δ ≤ 𝔽_p^×, p ≤ 61; the odd part of tors `B_2(ℤ/p)` is cyclic of order `odd((p²−1)/24)` for all primes ≤ 211.
7. **Prop. 4.1** (`BC_n = 0` for `n ≥ ℓ+a−1`) is extremely far from sharp: median ratio `(ℓ+a−1)/cd ≈ 5.7`; for `C_N` it says `2N−1` while `cd ≈ 3–4`.
8. **Abelian `G`:** `rank BC_1(G) = Σ_{g≠1} #{H' ≥ ⟨g⟩}` (PROVED, checked on 116 groups); `BC_n((ℤ/2)^r)` closed form checked for r ≤ 6, n ≤ 4.
9. **New values** not in the paper/Julia report (a selection): `BC_4(He₅) = (ℤ/2)^12`, `BC_4(C_N) ≠ 0` for `N ∈ {16,20,22,24,25,26,27,28,29,30}` but `= 0` for 17,18,19,21,23; `B_3(ℤ/43)` has rank 58 = g(X₁(43))+1 (checked three ways).
10. **Limits:** nothing here is a proof; `S₇`, `S₈`, `A₈`, `M₁₁` are out of reach; the arXiv paper could not be fetched (403), so Conjecture 4.2 is quoted from the student's notes.

## 1. Sources, and what I could not do

* **The paper (arXiv:2112.12801) could not be fetched.** `curl -sSL https://arxiv.org/abs/2112.12801` and the `/pdf/` URL both failed with
  `CONNECT tunnel failed, response 403` (the cloud egress proxy refuses `arxiv.org`). As instructed I did not look for a workaround. Every
  statement labelled **READ** below was therefore taken from the student's notes `docs/paper_notes/` (paraphrases, "they may contain errors")
  and from the Julia repository's `bc/REPORT.md` / `bc/validation_output.txt`, and I say which. I never saw the printed statement of
  Conjecture 4.2: I use the wording recorded in `docs/paper_notes/02_el_paper.md` §4.5 ("Let G be finite and H a maximal abelian subgroup;
  then cd(G) <= log2|H| and cd_Q(G) <= log3|H| + 1").
* **Julia repository** `JuanCaGC/combinatorial-burnside-groups` was cloned read-only into `vendor/groups` (gitignored) at commit `055d1b5`.
  Only `bc/REPORT.md` and `bc/validation_output.txt` were used, as sources of values (I read the prose "Method" section of REPORT.md, which describes
  the algorithm, but I never opened `BurnsideC.jl`, so `bc52.py` shares the *description* of the method with the Julia code but no code); nothing in that repo was modified.
* No Julia/GAP/Sage. Python 3.13 standard library only (no sympy/numpy were needed). All algebra is exact integer arithmetic
  (`int`, `fractions.Fraction` only for exact rational bookkeeping of characters). Floating point occurs *only* in `bc_explore.py`
  when a computed integer is compared with `log2`/`log3` (tolerance 1e-12; all comparisons are between integers and non-integers, never near ties).

## 2. The tool: `scripts/bc52.py`

`bc52.py` computes `BC_n(G)` from **Theorem 5.2** (Lemma 5.1): `BC_n(G) = (+)_{[H,Y]} B_n(H)/(C_{(H,Y)})`.

1. `G` is a multiplication table (`scripts/bc_groups.py`: permutation groups, metacyclic `<a,b | a^m, b^k = a^t, bab^-1 = a^r>`
   (cyclic, dihedral, dicyclic, Frobenius, `AGL(1,p)`), direct products, quotients (extraspecial 2^{1+4}_±), `He_p`, `SL_2(F_3)`, `PSL_2(F_8)`, ...).
2. All non-trivial abelian subgroups `H` (bitmasks), their `G`-conjugacy classes, `N_G(H)`, `Z_G(H)`, all `Y` with `H <= Y <= Z_G(H)`,
   `N_G(H)`-orbits of `Y` (= the classes `[H,Y]`), and the image `A` of `N_G(H) ∩ N_G(Y)` in `Aut(H)`.
3. `H` is decomposed as `⊕ Z/q_j` (`q_j` prime powers; relation lattice + Smith transformation) so that characters are vectors in `⊕ Z/q_j`.
4. `B_n(H)/(A)`: unknowns = distinct non-zero characters sets `S` (`|S| <= n`) generating `H^∨` (the identity `(b,b,rest) = (0,b,rest)` is used
   to *identify* variables); one row per multiset `β` of `n` characters for **(V)** and **(B)** (`b_i ≠ b_j`, both non-zero:
   `β = β_1 + β_2`) and one row per generator of `A` and per `S` for **(C_{(H,Y)})**. This is exactly the presentation in the proof of Lemma 5.1
   (the "operative" form of (B), see `docs/paper_notes/02` §3 and Question 2 to the authors).
   "Generates `H^∨`" is tested by a bitmask: `S` generates iff for every element `x` of prime order of `H` some `c ∈ S` has `c(x) ≠ 1`.
5. Cokernel by sparse unit-pivot elimination followed by an exact integer diagonalisation (`snf_diag`) of the remainder; the result is
   `Z^free ⊕ ⊕ Z/q` (primary decomposition), summed over the classes.

Guards: `with_limit` (SIGALRM time limit, `MemoryError`) and a budget on the number of generating multisets. **A computation that hits a guard returns
"not reached", which is never silently turned into a zero** (CSV `status = not_reached`).

Performance (pure Python, one core): all of `S_6` (720 elements) in well under a second per `n`; `B_3(Z/47)` 37 s; `B_3(Z/43)` 14 s. The practical limit is the
size of the dense remainder after unit elimination: `B_3(Z/64)` ran out of memory (55 000 remainder rows, entries up to 7e10, 8.7 M non-zeros), and
`B_3(Z/53)` also exceeded 6 GB. That limit (about 35 000 generating multisets) is what bounds the table.

## 3. Validation (before any new number was trusted)

`python3 scripts/test_bc52.py --all` runs every check below (185 checks, ~20 s). **All pass** (exit status 0).

**(a) Linear algebra.** The cokernel routine against the independent routine `audit_bc_py.coker_invariants` on 300 random integer matrices: 0 disagreements.

**(b) Values recorded by the Julia code (READ from `bc/validation_output.txt`, `bc/REPORT.md`; the table values are those printed in the paper §4, §6.2–6.5).**
`bc52.py` reproduces, with no free parameter, every recorded value that fits in Python's reach (`|G|` up to 720):
`BC_n(S_3)` (n=1..4), `S_4` (1..4), `S_5` (2,3), `S_6` (2,3: `(Z/2)^31 × (Z/4)^3 × Z/8`, `(Z/2)^5 × Z/4`), `A_5` (n=1..9), `A_6`, `PSL_2(7)`, `ASL_2(3)` (n=2..5),
`C_2×S_3` (n=1..4 and its four non-zero summands `[H_1,H_1],[H_1,H_3],[H_2,H_2],[H_3,H_3]`), `D_4`, `D_5`, `D_p` for `p = 7,11,13,17,19,23,31,101`,
`He_3`, `He_5` (n=2,3, and the class counts `3p+5`, `p+1`), `D_4×C_3`, `C_6×C_6`, `S_3×S_3`, `F_3^2`, `F_3^3`, `F_5^2`.
Also the REPORT.md numbers `B_2(F_p^2)` for `p = 3,5,7,11,13`, the rank formula `rank BC_1(AGL(1,p)) = 1 + σ(p-1) − τ(p-1)` for `p = 5..17`,
and the table `B_2(Z/m)`, `B_2(Z/m)/(−1)` (m = 2..13) of `docs/paper_notes/03` §2. Two values that are only in the student's notes (`docs/paper_notes/03` §7), not in
`validation_output.txt`, are also reproduced: `BC_n(PSL_2(F_8))` (n=2,3,4) and `BC_n(He_7)` (n=2,3).
Not reachable from Python: `S_7`, `S_8`, `S_9`, `A_8`, `M_11` (multiplication table of 5040+ elements).

**(c) Theorem 5.2 against the DIRECT definition** (relations (C) for all `g`, (V), (B2) *with* the `Θ_2` term; `scripts/audit_bc_py.py`, written from the spec only).
63 pairs `(G, n)` with `|G| <= 24` and `n = 2, 3` (11 of them chosen so that `BC_3(G) ≠ 0`, to avoid "0 = 0" agreements); **63 agreements, 0 disagreements**.
They involve 43 group names: 6 are the groups of the spec table (`C_3, C_4, S_3, D_5, S_4, C_2×S_3`); **37 names (34 isomorphism types) are others**: `C_2^2, C_2^3, C_2×C_4, C_2×C_2×C_4, C_3^2, C_6, C_8, C_9, C_10, C_12, C_2×C_6, C_5, C_7 (n=2,3), D_4 (n=2,3), D_6, D_7, D_8, D_9, D_10, D_11, Q_8, Q_16,
Dic_3, Dic_5, A_4 (n=2,3), C_2×A_4, SL_2(3), C_4⋊C_4, C_2^2⋊C_4, SD_16, M_16, D_4×C_2, Q_8×C_2, S_3×C_3, C_3×C_2^2, C_7⋊C_3`, ... Each agreement is evidence
that (i) my class/automorphism bookkeeping is right and (ii) the Möbius isomorphism of Theorem 5.2 is not contradicted, for that `(G,n)`.

**(d) Group library.** Associativity, order and the multiset of element orders of 21 constructed groups against known values (this caught one wrong expectation of mine,
for `2^{1+4}_-`, which has 11 involutions, not 15; the library was right).

**Limits of this validation.** (c) is evidence for "Theorem 5.2 ⇔ definition" on small groups; it is not a proof, and both programs share one reading of
(V) and (B) (the operative form, `docs/paper_notes/02` §3, Questions 2 and 6 to the authors). (b) trusts the Julia output as a faithful copy of the paper's values.

## 4. The data

`python3 scripts/bc_table.py` (first pass: 30 s and 30 000 generating multisets per block) then `python3 scripts/bc_pass2.py` (retry with 600 s / 100 000, partly completed: the container was restarted during it; unfinished pairs stay `not_reached`).

* **`data/bc_table.csv`**: `group, family, order, n, free_rank, torsion_invariants, torsion_primary, value, n_classes, n_classes_nonzero, seconds, status`.
  `torsion_invariants` = invariant factors `d_1 | d_2 | …` in run-length form (`2*5 4` = `2,2,2,2,2,4`); `torsion_primary` = prime powers with multiplicity (`2^5 4^1`); `n_classes` = number of classes `[H,Y]` (the column "#[H,Y]" of the brief); `seconds` = wall time of that `n`.
* **`data/group_invariants.csv`**: order, exponent, **max element order ℓ**, **a(G)** = max order of an abelian subgroup, orders of all maximal abelian subgroups, `ℓ+a−1`.
* Families (256 names; a few are isomorphic, e.g. `S3 = D3`, `D6 = S3xC2`, `Q8 = Dic2`): cyclic `C2..C64` (63), all other abelian groups of order ≤ 64 (53), dihedral `D3..D50` (48), dicyclic `Dic2..Dic25` (24), `S3..S6`, `A4,A5,A6`, `AGL(1,p)` p=5,7,11,13, Frobenius `C_p⋊C_k` (11), extraspecial of order 27 (2) and 32 (2), `He5, He7`, `SL2(3), ASL2(3), PSL2(7), PSL2(8)`, `SD16, M16, C4⋊C4, C2²⋊C4, C3²⋊C4, C3²⋊C2`, 30 direct products.
* Coverage: `n=1,2`: 256/256; `n=3`: 239 (not reached: cyclic `C49…C64` and a few abelian groups of order ≥ 49); `n=4`: 155 (cyclic from `C31` on, `D_n` n ≥ 31, `Dic` n ≥ 15 …); `n=5`: 97. Largest block computed: `B_3(ℤ/50)`; largest group: `S6` (720).
* A selection of values is in `R3_explore_tables.md` (§ "Selected values"). They match the paper/Julia where a source exists, e.g. `BC_2(ES27p) = ℤ^26`, `BC_3 = ℤ^4` (= He₃).

**Reading cd from finite data.** `cd(G)` is the last `n` with `BC_n ≠ 0` *if* `BC_m = 0` for all larger `m`; the table only reaches finitely many `n`. I call `cd` (COMPUTED lower bound) the largest computed `n` with `BC_n ≠ 0`, and a group *bracketed* if at least one further `n` was computed (zero). 122 groups are bracketed (102 with two further zeros), 155 for `cd_Q`.
Over the whole table **no group has `BC_n = 0` and `BC_{n'} ≠ 0` for some larger computed `n'`** (also for free rank): so the heuristic "once zero, zero" is not contradicted — but it is not proved. Genuine counterexamples to an upper bound only need a lower bound, so the violations below are real; the *absence* of violations only covers bracketed groups (and, separately, all groups through lower bounds).

## 5. Conjecture 4.2

**READ** (`docs/paper_notes/02` §4.5): *`G` finite, `H` a maximal abelian subgroup. Then `cd(G) ≤ log₂|H|`, `cd_Q(G) ≤ log₃|H| + 1`.* The corollary for `S_m` in the notes, `(m/3)·log₂3`, is `log₂ 3^{m/3}` — i.e. `|H|` is the **maximal order** of an abelian subgroup of `S_m` (the notes cite [3], Burns–Goldsmith, for it; I did not check). So `H` must be read as an abelian subgroup of maximal order `a(G)`: for *every* maximal abelian `H` the statement is false (e.g. `D_7`: `H = C₂` is maximal abelian, `cd(D_7) = 3 > log₂2`; 38–57 groups violate even the weakened versions).

**COMPUTED** (`bc_explore.py conj42`; full tables in `R3_explore_tables.md`):

| statement (H of maximal order a) | violations among bracketed groups | violations among ALL 256 groups (lower bounds) |
|---|---|---|
| `cd ≤ log₂ a` (literal) | C₃, D₃=S₃, C₇, D₇, C₇⋊C₃, AGL(1,7), PSL₂(7): **8**, all with `a ∈ {3,7}` | the same 8 |
| `cd ≤ ⌈log₂ a⌉` | 0 | 0 |
| `cd ≤ ⌊log₂(a+1)⌋` | 0 | 0 |
| `cd_Q ≤ log₃ a + 1` (literal) | 0 | 0 |

* The smallest counterexamples to the literal integral statement: `C₃` (BC₂ = ℤ, cd ≥ 2 > 1.58), `S₃` (BC₂ = ℤ/2), `C₇` (BC₃ = ℤ/2, cd ≥ 3 > 2.81). The first two follow from values printed in the paper (READ: Julia report, §4/§6.3); all are COMPUTED here by two independent programs for `C₃, S₃, C₇` (bc52 and the direct definition `audit_bc_py.py`).
* The failing values of `a` are 3 and 7, i.e. `a = 2^k − 1`, where `log₂(a+1)` is the integer `k`. **CONJECTURE 4.2′**: *`cd(G) ≤ ⌊log₂(a(G)+1)⌋`.* Since `cd` is an integer, the printed bound means `cd ≤ ⌊log₂ a⌋`; `⌊log₂(a+1)⌋` equals it except when `a = 2^k − 1`, where it is one larger; it is always `≤ ⌈log₂ a⌉`. It is attained by 101/122 bracketed groups: all of `S₃, S₄, S₅, S₆, A₅, A₆, PSL₂(7), PSL₂(8), ASL₂(3)`, all abelian 2-groups of order ≤ 16, `Q₁₆`, the extraspecial 2-groups of order 32 (`a=8, cd=3`) …
  The 21 bracketed groups where it is *not* attained all have `a ∈ {15,17,18,19,21,23}` and `cd = 3` (cyclic-type groups where `BC_4` vanishes although `⌊log₂(a+1)⌋ = 4`).
* For `S_m` (READ in notes: `BC_4(S₈) = (ℤ/2)^23`, `cd(S₈) ≥ 4`; `(8/3)log₂3 = 4.2`): consistent but beyond Python's reach, not recomputed.
* **Rational version.** `cd_Q(G) = log₃a+1` exactly for `C₃, C₉, C₃×C₃` (`cd_Q = 2,3,3`; bound 2, 3, 3) and, as lower bounds, `cd_Q ≥ 4` for `C₂₇, C₃×C₉, C₃³` (`BC_4(C₂₇) = ℤ`, `BC_4(C₃×C₉) = ℤ⁵`, `BC_4(C₃³) = ℤ²⁷`; bound exactly 4; `BC_5` not reached): **if** `BC_5⊗ℚ = 0` there, the rational bound is sharp on 3-groups.
* **Integral version, 2-groups.** `cd = log₂|G|` for every abelian 2-group of order ≤ 16 (`BC_k(G) ≠ 0`, `k = log₂|G|`): the bound is attained by `(ℤ/2)^r` (r ≤ 6 via the closed form of §8), `C₄, C₈, C₁₆, C₂×C₄, C₄×C₄, …`.
* **What a proof would need.** An argument that a symbol with `n > ⌊log₂(a+1)⌋` characters can be reduced to one vanishing by (V)/(4.3): the combinatorial core is that `n` characters of `H^∨` have `2^n − 1` non-empty subset sums, which must hit 0 once `2^n − 1 > |H|`-ish (pigeonhole, but with *signed* sums coming from (B)). This is my heuristic reading of why `2^k−1` appears; it is **not** a proof. The count `2^n − 1 ≤ |H|` is exactly `n ≤ log₂(|H|+1)`.

## 6. The dihedral groups

**(READ, Paper §6.2 via the notes; "computer experiments suggest")** for `p >= 5` prime
`BC_2(D_p) = Z^{(p-5)(p-7)/24} × (Z/2)^{(p-3)/2} × Z/((p^2-1)/12)`.

* **COMPUTED.** `python3 scripts/bc_explore.py dihedral`: the formula holds for **all 28 primes `5 <= p <= 113`** (Julia checked `p <= 23`, 31, 101).
* **COMPUTED, consequence of Thm 5.2 + data.** For *every* `n = 3..60` (58 values, odd and even, prime or not):
  `BC_2(D_n) = (Z/2)^{2[n even]} ⊕ ⊕_{d | n, d >= 3} ( B_2(Z/d)/(−1) )^{τ(n/d)}`.
  (Classes `[C_d, C_e]`, `d | e | n`, `d >= 3`, are acted on by `±1`; the extra `(Z/2)^2` for even `n` comes from the Klein four-subgroups, whatever `n mod 4` is.
  Check: `n = 4` gives `Z/2 ⊕ (Z/2)^2 = (Z/2)^3` and `n = 6` gives `(Z/2)^2 ⊕ Z/2×Z/4 ⊕ (Z/2)^2 = (Z/2)^5 × Z/4`, the paper's two values.)
  This is a statement about the bookkeeping of the classes, it is not an independent test of the definition.
* **What drives the formula: `B_2(Z/p)`** (all COMPUTED, `bc_explore.py cyclic`, primes `5 <= p <= 211`; 41 primes):
  1. `rank B_2(Z/p) = (p−1)/2 + (p−5)(p−7)/24 = 1 + (p^2−1)/24`. Holds for every prime tested.
  2. The **odd part of the torsion of `B_2(Z/p)` is cyclic of order the odd part of `(p^2−1)/24`**, for every prime tested (the notes say "no simple pattern": for the odd part there is one).
  3. The 2-part is irregular. `|torsion| = (p^2−1)/24` exactly for most primes, but the 2-part is larger by a factor 2, 4, 2, 4, 8, 8, 2, 4, 8, 256, 2, 16, 4, 2 at
     `p = 17, 31, 41, 43, 73, 89, 97, 109, 113, 127, 137, 151, 157, 193`. I found no rule for these primes (not `p mod 8`, not `p mod 24`).
  4. **CONJECTURE XD** (`bc_explore.py xdelta`; 97 of 97 cases: primes `5..61`, *every* subgroup `Δ <= F_p^*`): let `Δ' = <Δ, −1>` and `X_{Δ'}(p)` the intermediate modular curve
     between `X_1(p)` and `X_0(p)`. Then `rank B_2(Z/p)/Δ = g(X_{Δ'}(p))` if `−1 ∈ Δ`, and `g(X_{Δ'}(p)) + (p−1)/|Δ'|` if `−1 ∉ Δ`.
     (`Δ = {±1}`: `X_1(p)`, the paper's `D_p` case and the Paper's remark that the rank "is related to `X_1(p)`"; `Δ = F_p^*`: `X_0(p)`; `Δ = 1`: `B_2(Z/p)` itself.)
     The genus formulas are the standard ones (`g = 1 + μ/12 − e_2/4 − e_3/3 − c/2`); I used them only as arithmetic functions.
     Consequence (with Thm 5.2): `rank BC_2(AGL(1,p)) = g(X_0(p)) + Σ_{d | p−1, d>1} τ((p−1)/d)·rank B_2(Z/d)`; this agrees with the direct computation for `p = 5,7,11,13,17,19,23,29`
     (the Julia report says it found "no pattern" for `BC_2(AGL(1,p))`).
  5. **CONJECTURE B2** (126 of 126: all `N = 5..130`): `rank B_2(Z/N) = g(X_1(N)) + c(N) − φ(N)/2 − δ(N)` with `c(N)` the number of cusps of `X_1(N)`, `δ = 0` for odd `N`,
     `φ(N)/2` for `N ≡ 2 (4)`, `φ(N)/4` for `4 | N`; and **B2q**: `rank B_2(Z/N)/(−1) = g(X_1(N)) + (c(N) − φ(N))/2 − δ(N)`. So the free rank of `B_2([C_N,C_N])` is not only
     `g(X_1(N))` (that is true for prime `N`) but exceeds it by `(c − φ)/2 − δ` (0 for `N` prime or twice a prime, 1 for `N = 9`, 4 for `N = 15`, ...).
  6. `B_3(Z/p)` (COMPUTED, `p <= 47`): free rank `= g(X_1(p))` for `11 <= p <= 47` **except `p = 43`, where it is `58 = g + 1`**. I double-checked `p = 43` three ways
     (the table run; a second elimination with shuffled relations and variables; an independent rank modulo `2^61 − 1`: `12383 − 12325 = 58`). I have no explanation. The odd torsion
     of `B_3(Z/p)` is again that of `B_2(Z/p)` for these primes.

  **What a proof would need.** The introduction of the paper (READ) says `B_n(G)⊗Q = H_0(Γ(n,G), F_n)⊗Q` (KPT). For `n = 2` and `G = Z/N` this is a Manin-symbol type space
  for `Γ_1(N)`; B2/B2q/XD say its dimension is `g + (number of cusps)/2` in the cases above, which is the size of a `±`-eigenspace of the relative homology `H_1(X, cusps)` (my
  reading, not checked: I have no modular-symbols software here). To prove B2 one would have to compute that coinvariant space for all `N`; XD needs the same for the intermediate groups.
  The torsion statements (items 2, 3, 6) are about the integral structure and I have no idea how to attack them.

## 7. How sharp is Proposition 4.1 (`BC_n = 0` for `n ≥ ℓ + a − 1`)?

**READ** (`docs/paper_notes/02` §4.4): `ℓ` = maximal element order, `a` = maximal order of an abelian subgroup; the paper's proof uses (4.3) (from [8]); the bound itself is the notes' sharpening of the paper's proof.
**COMPUTED** (`bc_explore.py vanishing`, 122 bracketed groups): the bound is never sharp. Minimal slack `(ℓ+a−1) − cd`: 2 (for `C₂`: bound 3, cd 1); median ratio `(ℓ+a−1)/cd = 5.7` (the ratio is smallest, 17/4, for elementary abelian 2-groups, where ℓ = 2).
Examples (bound `ℓ+a−1` vs observed last non-zero n): `A₅` 9 vs 2, `S₄` 7 vs 2, `S₅` 11 vs 2, `S₆` 14 vs 3, `PSL₂(7)` 13 vs 3, `C₁₃` 25 vs 3, `D₁₃` 25 vs 3, `C₂₃` 45 vs 3, `(ℤ/2)⁴` 17 vs 4; for `C_{2^k}` the bound is `2^{k+1}−1` while `cd = k`.
The data support a **logarithmic** truth (Conjecture 4.2′) and rule out any bound of the form `n ≥ c·a`. (`A₅` is the only group in the notes where the rigorous bound 9 was reached by computation, giving `BC_n(A₅) = 0` for all `n ≥ 3`; my `A₅` row repeats `n = 1..9`.)

## 8. Abelian groups

**Setup (READ, Paper (6.1)).** For abelian `G`: `BC_n(G) = ⊕_{H'' <= H' <= G} B_n(H'') = ⊕_{H'' <= G} B_n(H'')^{s(G/H'')}`, `s(Q) = #subgroups of Q`.
So everything is determined by the function `H ↦ B_n(H)` and the subgroup counts of quotients. (`bc_explore.py abelian`.)

* **n = 1 (PROVED here from (6.1)).** `B_1(H) = Z^{φ(|H|)}` if `H` is cyclic and `0` otherwise (a single character generates `H^∨` iff it is a generator; no relation (V)/(B)
  can act on one entry). Hence `BC_1(G)` is free of rank `Σ_{1 ≠ g ∈ G} #{H' <= G : <g> <= H'}`. COMPUTED check: equal to the table's rank for **all 116 abelian groups** with `BC_1` in the table.
* **G = (Z/2)^r.** COMPUTED: `B_n(F_2^m) = 0` for `m ≠ n` and `B_n(F_2^n) = (Z/2)^{2^{n(n−1)/2}}` in every case reached (`n <= 4`), the latter is the "Steinberg" pattern of `REPORT.md`.
  Granting it (**CONJECTURE for n >= 5**) (6.1) gives
  `BC_n((Z/2)^r) = (Z/2)^{ 2^{n(n−1)/2} · [r choose n]_2 · S_2(r−n) }` for `n <= r` and `0` for `n > r`, where `[ ]_2` is the Gaussian binomial and `S_2(k) = Σ_j [k choose j]_2` the number of subgroups of `F_2^k`.
  Verified against the table for all 18 cases `r <= 6`, `n = 2,3,4` (e.g. `BC_4((Z/2)^6) = (Z/2)^208320`, `BC_2((Z/2)^6) = (Z/2)^87234`). In particular `cd((Z/2)^r) = r = log_2|G|`
  (provided the Steinberg pattern persists), so the conjecture 4.2 bound is attained by elementary abelian 2-groups.
* **G cyclic or general abelian: no closed form beyond what `B_n(H)` allows.** For `n = 2` the ranks are B2/B2q/XD above; for `n >= 3` I have only the data (`data/bc_table.csv`).
  I did not find a closed form for the **torsion** of `BC_n(G)` of abelian `G` in terms of its type (it inherits the irregular 2-part of `B_2(Z/p)`).
## 9. Conjectures, with the evidence and what a proof would need

| id | statement | evidence | label | what is needed |
|---|---|---|---|---|
| 4.2′ | `cd(G) ≤ ⌊log₂(a(G)+1)⌋`, `a(G)` = max order of an abelian subgroup | 0 violations in 256 groups (lower bounds); attained by 101/122 bracketed groups | CONJECTURE | a reduction argument for symbols with many characters (heuristic: `2^n−1` subset sums); finite data cannot show `BC_m = 0` for all `m > n` |
| 4.2-Q | `cd_Q(G) ≤ log₃ a(G) + 1` (as printed) | 0 violations; attained by 98/155; lower bounds `cd_Q ≥ 4` for `C₂₇, C₃×C₉, C₃³` equal the bound | READ + COMPUTED consistency | same; `BC_5 ⊗ ℚ = 0` for the three 3-groups would need `B_5` of a group of order 27 (≈ 170 000 multisets, out of reach here) |
| D | `BC_2(D_p)` formula of Paper §6.2 | p = 5..113 (28 primes) | READ (paper), confirmed | follows from XD/B2q for `Δ = ±1` + torsion statement |
| D′ | `BC_2(D_n) = (ℤ/2)^{2[n even]} ⊕ ⊕_{d|n,d≥3}(B_2(ℤ/d)/(−1))^{τ(n/d)}` | n = 3..60 | COMPUTED; derivable from Thm 5.2 by classifying `[H,Y]` | a hand classification of the classes `[H,Y]` of `D_n` (the `(ℤ/2)²` from the Klein four-groups for even `n`) — routine but I did not write it out |
| B2 | `rank B_2(ℤ/N) = g(X₁(N)) + c(N) − φ(N)/2 − δ(N)` | N = 5..130 | CONJECTURE | identify `B_2(ℤ/N)⊗ℚ` (KPT: coinvariants `H₀(Γ₁(N), F₂)`) with a modular-symbol space; count |
| B2q | `rank B_2(ℤ/N)/(−1) = g(X₁(N)) + (c−φ)/2 − δ` | N = 5..130 | CONJECTURE | same |
| XD | `rank B_2(ℤ/p)/Δ = g(X_{⟨Δ,−1⟩}(p)) [+ (p−1)/|⟨Δ,−1⟩| if −1 ∉ Δ]` | 97 pairs `(p,Δ)`, p ≤ 61 | CONJECTURE | as above, for the intermediate groups `Γ_Δ(p)` |
| T-odd | odd part of `tors B_2(ℤ/p)` is cyclic of order `odd((p²−1)/24)` | 41 primes ≤ 211 | CONJECTURE | none known (integral structure) |
| T-2 | 2-part of `tors B_2(ℤ/p)` irregular (extra factors at p = 17, 31, 41, 43, 73, 89, 97, 109, 113, 127, 137, 151, 157, 193) | same | OBSERVATION | unexplained |
| B3 | `rank B_3(ℤ/p) = g(X₁(p))` for 11 ≤ p ≤ 47, except `p = 43` (58 = g+1) | p ≤ 47; p = 43 checked three ways | OBSERVATION | unexplained; p = 53, 59, 61 not reached |
| E2 | `B_n(F₂^m) = 0` for `m ≠ n`, `B_n(F₂^n) = (ℤ/2)^{2^{n(n−1)/2}}` ⇒ closed form of `BC_n((ℤ/2)^r)` | n ≤ 4 (and r ≤ 6) | CONJECTURE for n ≥ 5 (REPORT.md: Steinberg module n = 2,3,4) | Steinberg-module identification for all n |
| 1 | `rank BC_1(G) = Σ_{g≠1}#{H' ≥ ⟨g⟩}` for abelian G | 116 groups; short proof in §8 | PROVED | — |

**Other observations (COMPUTED, no claim).**
`BC_4(C_N) ≠ 0` for `N ∈ {16,20,22,24,25,26,27,28,29,30}` and `= 0` for `N ∈ {2..15,17,18,19,21,23}` (not monotone in `N`; `N ≥ 31` not reached). The values are 2-torsion for 16, 20, 22…30 except `BC_4(C₂₇) = ℤ`.
`BC_4(He₅) = (ℤ/2)^12` (the paper gives only n = 2,3; `a(He₅) = 25`, `⌊log₂ 26⌋ = 4`: attained). `BC_4(C₅×C₅) = (ℤ/2)^6`, `BC_4(C₄×C₄) = (ℤ/2)^7`.
Free rank vs torsion for `C_p`: the free rank of `BC_n(C_p)` is positive exactly for `n ≤ 2` (p = 3,5,7) and `n ≤ 3` (11 ≤ p ≤ 47; n = 4 is reached only for p ≤ 29), so `cd_Q(C_p) = 2` resp. `3`; `BC_4(C_p)` is `0` for p ≤ 23 and `ℤ/2` (pure torsion) for p = 29, and `BC_3(C_7) = ℤ/2` is pure torsion: the torsion survives one step longer than the free part.

## 10. What I did not do / could not verify

* **The paper itself** (arXiv 403): the statement of Conjecture 4.2 and all "READ" values from the paper come through the student's notes and the Julia report. Nothing here confirms that the notes quote the paper correctly.
* **No proof** of any CONJECTURE. Everything labelled COMPUTED is only as good as `bc52.py`, which is validated (§3) but shares with the Julia code and the audit script the same reading of relations (V) and (B) (operative form from the proof of Lemma 5.1); agreement tests the *implementation* and Theorem 5.2's decomposition, not that this reading is the paper's.
* **Not reachable:** `S₇, S₈, S₉, A₈, M₁₁` (the notes' values were not recomputed); `BC_n` for `n ≥ 4` on most groups with an abelian subgroup of order ≥ 30; `B_3(ℤ/p)` for p ≥ 53. The ceiling is memory, not time: the unit-pivot elimination leaves a dense remainder (entries up to 7·10¹⁰ for `B_3(ℤ/64)`); a modular/p-adic or better pivoting strategy would be the next step (not done).
* **Second pass incomplete:** `scripts/bc_pass2.py` was cut short by a container restart (it ran ≈ 20 minutes of a 45-minute cap); the 126 remaining `not_reached` rows are *not* zeros. `cd` is therefore only a lower bound for the 134 groups that are not bracketed.
* `cd` from finite data (see §4); no group has a "comeback", but that is not a theorem. The rigorous vanishing bound `ℓ+a−1` was reached by computation only for `A₅`.
* `cd_p` (the `𝔽_p`-versions of Paper (4.4)) was not computed.
* No restriction map / ring structure, no Lean changes. `data/` contains CSV only; the group list has a few isomorphic duplicates (e.g. `S3`/`D3`).
* The genus/cusp/elliptic-point formulas for `X_1(N)` and `X_Δ(p)` are standard facts that I typed from memory; they were not cross-checked against Sage/PARI (not available). If one of them were wrong in a systematic way, B2/B2q/XD would be a coincidence of that error with the data across 126+97 cases, which I consider unlikely but did not exclude (`g(X₀(p))` for p ≤ 53 agrees with the known genera of `X₀(p)`: 1,1,2,2,2,2,3,3,4,4 for p = 11,17,19,23,29,31,37,41,43,47 — from my memory too).

## 11. Reproduce

```bash
python3 scripts/test_bc52.py --all          # 185 checks (~20 s)
python3 scripts/bc52.py S4 2 3 --classes    # one group
python3 scripts/bc_table.py --jobs 4        # first pass of the table (~6 min)
python3 scripts/bc_pass2.py --minutes 45    # retry missing pairs (memory heavy)
python3 scripts/bc_explore.py               # all analyses (→ R3_explore_tables.md)
```
Files: `scripts/{bc52,bc_groups,bc_table,bc_pass2,bc_explore,test_bc52}.py`, `data/{bc_table,group_invariants}.csv`, `docs/reports/R3_explore_tables.md` (generated).
