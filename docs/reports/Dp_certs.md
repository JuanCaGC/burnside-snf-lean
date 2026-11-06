# Task Dp-certs — kernel-checked evidence for the `BC₂(D_p)` formula, p = 5 … 31

Branch `claude/dp-certs-635c3a`. AI-written (Claude). Labels: **MEASURED** = I ran it on this Mac (24 GB, other Lean sessions running); **NOT DONE** = not attempted or not achieved.

## 0. What this is, and what it is not

**Statement checked (MEASURED, kernel).** For every prime `p ∈ {5, 7, 11, 13, 17, 19, 23, 29, 31}`, for the abelian group `Q_p` presented by the Lean definition `interiorMat p` (`SNFCert/DpCerts/Interior.lean`),

`Nonempty (Coker (interiorMat p) ≃+ (Fin (predRank p) → ℤ) × Π i, ZMod ((predTors p).get i))`, with `predRank p = (p−5)(p−7)/24` and `predTors p` = invariant factors of `(ℤ/2)^{(p−3)/2} × ℤ/((p²−1)/12)` (`Formula.lean`),

and the invariant-factor list is a divisibility chain (`strict`). **No prime disagrees with the formula** (table in §3), so there is no major finding to report.

**What this does NOT show.**
* It checks the PRESENTATION `Q_p` (interior presentation of `research_theory_claude.md` §3.1). That `Q_p = BC₂(D_p)` needs Theorem 5.2 / Lemma 5.1 of the paper for general `D_p`; it is **not proved here** (NOT DONE). Only for `p = 5, 7` is there independent evidence: the Julia Theorem-5.2 matrices of `D₅`, `D₇` give isomorphic groups (§4).
* It is not the general-`p` proof; it is finite evidence for nine primes (and for the hand proof's presentation).
* The Smith certificates come from Python (`scripts/dp_interior.py` → `scripts/snf_py.py`, untrusted); Lean's kernel re-checks them. The untrusted generator can only make the check fail.
* The equivalence of `Z/2 × Z/m` with `Z/2m` for odd `m` (CRT) used inside `predTors` is not formalised: the formula is stated in invariant-factor form (REVIEW docstring in `Formula.lean`).

## 1. Presentation and indexing (REVIEW for the student)

`Q_p`, `p` odd prime (report §3.1): generators `y_{a,b}`, `a,b ∈ ℤ/p` non-zero; `y_{a,b} = y_{b,a} = y_{−a,−b}`; (V) `y_{a,−a}=0`; (B) `y_{a,b} = y_{a−b,b} + y_{a,b−a}` for non-zero `a ≠ b`, **including `b = −a`**.

Indexing (identical in `scripts/dp_interior.py` and in Lean):
* code of `(a,b)` (residues `0..p−1`) is `a·p+b`; the orbit under swap/negation has the 4 images `(a,b),(b,a),(−a,−b),(−b,−a)`; representative = least code;
* columns = representatives with both coordinates non-zero, increasing (`gens p`; `gens 5 = [6,7,8,9,12,13]`, checked by the kernel);
* rows = (V) rows for `0 < a, 2a < p` (`vRows`), then one (B) row per generator with `a ≠ b` (`bRows`). The four instances of a (B) orbit give literally the same row, so nothing is lost. The matrix is square (`#gens = #rows`) for all `p` tried.
* `interiorRows 5` is written out and checked in Lean (`interiorRows_five`), and I checked two of its rows by hand against (B) (e.g. `y₁₂ = y₁₃ + y₁₁`).

Lean: `interiorRows p : SparseMat`, `interiorMat p : Matrix (Fin (numRows p)) (Fin (numGens p)) ℤ := SparseMat.toMat _ _ (interiorRows p)` — all by plain structural recursion on `List`/`ℕ`; `REVIEW:` docstrings on each definition; the module header warns about `Q_p = BC₂(D_p)`.

## 2. How the theorem is obtained (and one obstacle)

**Planned route (works only for small p).** `#snf_cert "certs/dp/dp<p>_interior.txt" strict target (interiorMat p) as …`. MEASURED: p = 5, 7, 11 succeed (wall 14 s cold / 4.9 s / 10 s including ≈ 4 s start-up); **p = 13 fails** with `(deterministic) timeout at whnf` (18 s), p = 17 after 72 s. Cause (my reading of `Cmd.lean`, not instrumented): `elabTarget` evaluates the target entry by entry with `Lean.Kernel.whnf`, one fresh call per entry, so `interiorRows p` is recomputed `m·n` times; the kernel proof itself shares that work. I did not change `Cmd.lean`.

**Route used for all p.** (1) `#snf_cert … strict as dp<p>_file` certifies the matrix `A` of the file; (2) `decide +kernel` proves `numRows p = m`, `numGens p = n` and `toMat A = toMat (interiorRows p)` (one cached evaluation of `interiorRows p`); (3) `coker_interior_of_rows` (`Interior.lean`) transports the isomorphism to `interiorMat p`; the numbers are matched with `predRank p`/`predTors p` by definitional unfolding. The final theorem `dp<p> : FormulaStatement p ∧ List.IsChain (· ∣ ·) (predTors p)` is stated about `interiorMat p`, not about the file. This is the fallback suggested in the task brief.

`#print axioms dp<p>`: `[propext, Classical.choice, Quot.sound]` for every p (MEASURED, printed at build). `formula_matches_D5_D7`: no axioms.

## 3. MEASURED table

One Lean process per row (`lake env lean` on a file with that single p; `scripts/memtime.py`), `snfCert.verbose true`. "kernel" = the five certificate checks of `#snf_cert` (as it logs); "wall" = whole process including ≈ 4 s start-up and the transport `decide +kernel`s; "peak RSS" = process tree, of which ≈ **5.7 GB is the baseline** (mapped Mathlib pages: a file that only imports `SNFCert.Cert.Cmd`/`Interior` shows 5.70 GB), so the p-dependent part is the difference. (`memtime.py` prints the unit "GB" but the number is in MB: "5702" means 5.7 GB.) Generator (Python SNF) time was ≤ 0.1 s for all p ≤ 23 and not recorded for 29, 31 (a few seconds at most).

| p | matrix (rows × cols, nonzeros) | cert file | kernel | wall | peak RSS | free rank found / formula | invariant factors found by the kernel | formula prediction | agree |
|---|---|---|---|---|---|---|---|---|---|
| 5 | 6×6, 12 | 0.6 KB | 0.05 s | 4.1 s | 5.8 GB | 0 / 0 | [2,2] | [2,2] | yes |
| 7 | 12×12, 27 | 1.9 KB | 0.13 s | 4.2 s | 5.8 GB | 0 / 0 | [2,2,4] | [2,2,4] | yes |
| 11 | 30×30, 75 | 11 KB | 0.7 s | 4.9 s | 6.0 GB | 1 / 1 | [2,2,2,2,10] | [2,2,2,2,10] | yes |
| 13 | 42×42, 108 | 22 KB | 1.3 s | 6.3 s | 6.1 GB | 2 / 2 | [2,2,2,2,2,14] | same | yes |
| 17 | 72×72, 192 | 63 KB | 4.0 s | 11.4 s | 6.8 GB | 5 / 5 | [2⁷,24] | same | yes |
| 19 | 90×90, 243 | 99 KB | 6.3 s | 14.6 s | 7.3 GB | 7 / 7 | [2⁸,30] | same | yes |
| 23 | 132×132, 363 | 211 KB | 12.9 s | 26.8 s | 8.6 GB | 12 / 12 | [2¹⁰,44] | same | yes |
| 29 | 210×210, 588 | 533 KB | 35.1 s | 72.4 s | 10.6 GB | 22 / 22 | [2¹³,70] | same | yes |
| 31 | 240×240, 675 | 696 KB | 51.4 s | 129.5 s | 11.7 GB | 26 / 26 | [2¹⁴,80] | same | yes |

(2ᵏ means k copies of 2. Prediction = rank `(p−5)(p−7)/24`, torsion `(ℤ/2)^{(p−3)/2} × ℤ/((p²−1)/12)` in invariant-factor form: e.g. p=7: `(ℤ/2)²×ℤ/4`; p=13: `(ℤ/2)⁵×ℤ/14`; p=11: `(ℤ/2)⁴×ℤ/10`.) Kernel time grows ≈ p⁵ (dense-ish `U`, `V`); p = 37 and above would exceed what I considered "cheap" (> 4 min, > 13 GB) and were not tried.

The table was measured per prime; the combined module `Certs.lean` (all nine) is built once by `lake build` (CI run, §6).

## 4. Cross-check with the Julia Theorem-5.2 certificates (`CrossCheck.lean`)

MEASURED (kernel): `Q5_iso_D5 : Nonempty (Coker (interiorMat 5) ≃+ Coker (SparseMat.toMat 26 16 D5.A))` and `Q7_iso_D7 : … (… 50 29 D7.A)`, obtained by composing `dp5`/`dp7` with `D5_sparse_group`/`D7_sparse_group` (`SparseInstances.lean`) through `AddEquiv.uniqueProd` (the free part has rank 0). Also `formula_matches_D5_D7`: `predRank/predTors` equal `0,[2,2]` and `0,[2,2,4]`, the lists of the Julia certificates. So for `p = 5, 7` two independently produced presentations (Julia's Theorem-5.2 matrix, 26×16 / 50×29, and the interior one, 6×6 / 12×12) define isomorphic groups. Scope: that is a statement about those matrices; it does not by itself prove either is `BC₂(D_p)`.

## 5. Files

`scripts/dp_interior.py` (generator; `--predict`), `certs/dp/dp<p>_interior.txt` (9 certificates), `SNFCert/DpCerts/{Interior,Formula,Certs,CrossCheck}.lean`, lakefile: input_dir `certsDp` + lib `SNFCertDpCerts` (own library because `Certs.lean` reads `certs/dp/` at elaboration time and Lake needs the `needs`; declared after the aggregate), `scripts/check_layers.py`: one `ALLOWED` entry (Core, Pres, BC, Examples, itself — no violation), `SNFCert.lean`: imports of the four modules, NOTES.md section.

## 6. Gates

MEASURED: `bash scripts/ci.sh` — ALL GATES PASSED (lake build 190 s incl. the new library with all nine primes; forbidden tokens, axioms gate, python suites, layer check, data-file deps, bc_auto tests, target-axiom test, downstream, lake data-file rebuild test).

## 7. NOT DONE / suggestions

* `Q_p = BC₂(D_p)` for general `p` (Theorem 5.2 / Lemma 5.1 for `D_p`); a Lean proof of the formula for all `p` (the research report's argument uses Reiner's classification of `ℤ[C₂]`-lattices, Tate cohomology, …).
* The paper-form statement `(Fin r → ℤ) × (Fin k → ZMod 2) × ZMod m` (needs CRT-type lemmas on `Π ZMod`); only the invariant-factor form is stated.
* Composite `N` (the definition ignores `gcd(a,b,N)=1`); the report's Theorem C for `N ≥ 4` is not checked here.
* Making `#snf_cert … target` cheaper for definitional targets (evaluate the target once instead of per entry) would let `target (interiorMat p)` work for p ≥ 13 directly.
