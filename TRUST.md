# TRUST.md — what you must trust when you use `SNFCert`

Short version: if `lake build` is green, `#print axioms` of a theorem lists only `propext, Classical.choice, Quot.sound`,
no file switches the kernel off (`set_option debug.skipKernelTC true`, a standard Lean option that `#print axioms` does **not** reveal;
the CI token gate forbids it in this repository and `#snf_cert`, `#bc_cert`, `#bc_auto` refuse to run under it), and you accept the **statements** listed in §2, then the theorem is true. Nothing produced by Julia, OSCAR, Python or an
exporter has to be trusted: bad data makes `decide +kernel` fail, or at most proves a true statement about a *different* matrix than the one you meant: the kernel certifies the cokernel of the matrix it is given, and that this matrix is the relation matrix of `BC_n(G)` is a separate link (see §3 and the `bc_of_check` hypothesis `hA`). For `#snf_cert` the user can now fix the matrix with `target <term>` (§3c), after which a certificate of another matrix is rejected by the kernel.

Provenance: almost all proofs were written with AI assistance (Claude) and are logged in `NOTES.md`; the *statements* are the
student's to review (`CLAUDE.md`, rule 2). Pointers below are `file:line` in the tree at the time of writing (`f690ab6`+; those in `Core`, `Torsion`, `Checker`, `Sparse`, `BC2*`, `Cert/Lemmas`, `Cert/Target`, `Cert/Parse` and `Lib/BCCert` were re-checked on 2 Dec 2026 and a few that had drifted were updated; the per-theorem pointers of `trust_map.md` were not);
`docs/guide/lean/trust_map.md` has the per-theorem version. If code moves, re-check them.

Canonical status: [`docs/STATUS.md`](docs/STATUS.md); map of the documentation: [`docs/README.md`](docs/README.md). The paper convention is **arXiv v1 (December 2021), `H ≠ 1`, `n ≥ 1`**. Degree `n = 0` is out of scope (decision of the student, 28 Nov 2026), and so is the trivial-stabilizer sector of the later PDFs identified above.

The later source texts are [Tschinkel, 3 May 2022](https://math.nyu.edu/~tschinke/papers/yuri/21bcn/bcn.pdf) and [Zhang, 15 January 2024](https://zhijiazhangz.github.io/bcn.pdf).
Their pp. 5–8 distinguish the full group from `BC_n(G)^nontriv` and give (B) with an equal-character case split. The model uses the nontrivial quotient.
The operational `RelB` agrees with that case-split presentation by a manual argument, not a Lean theorem. The literal single formula in arXiv v1 gives a different group for `C₃`, `n = 2` (`ℤ ⊕ ℤ/2` instead of `ℤ`); see the worked presentation in `paper/writeup.tex` and `scripts/bn_variants_check.py`.
This comparison does not claim that the full later PDFs were checked.

## 1. Trusted (the base of every theorem)

| what | why it is needed | pointer |
|---|---|---|
| the Lean 4.35.0 **kernel**, including accelerated `Nat`/`Int` arithmetic and the reduction behind `decide +kernel` | any Lean proof; `decide +kernel` adds **no** axiom (unlike `native_decide`, forbidden here) | `CLAUDE.md` "Hard rules" 1; `docs/guide/lean/trust_map.md` §0 row K |
| the three standard axioms `propext`, `Classical.choice`, `Quot.sound` | Mathlib | `SNFCert/Axioms.lean:13-70` (audit file); `docs/reports/C10_audit_merged.md` §8 (77 `#print axioms` lines at the time of that report: 73 standard, 4 `[propext]`, none with `sorryAx`/`ofReduceBool`; the axioms gate run of 2 Dec 2026 audits 248 declarations: 236 with exactly the three standard axioms, 12 with a subset; on 11 Nov 2026 it audited 246: 234 and 12, `docs/reports/review_fixes_2026_11.md`) |
| **Mathlib** pinned at tag `v4.35.0` meaning what you think (`Matrix`, `Submodule`, quotients, `ZMod`, `Equiv.Perm`, `DihedralGroup`, `Multiplicative`, `IncidenceAlgebra.mu`) | the statements are written with them | `lakefile.toml`, `lake-manifest.json`; `docs/guide/lean/trust_map.md` §0 row M |

## 2. Trusted: the statements (Lean cannot check that a statement says what you mean)

* **Core, P1.** `rowSpan`, `Coker`, `IsDiagRect`, `diagEntry`, `freeRank`, `torsionInvariants` (`SNFCert/Core.lean`), the theorems
  `coker_equiv_pi_zmod` (`Core.lean:157`) and `coker_equiv_free_prod_torsion` (`Torsion.lean:154`), `Certificate.check` and
  `Certificate.sound` (`Checker.lean:57`, `:91`). Protected: `CLAUDE.md` rule 2 forbids changing them.
* **`toMat`** (`Checker.lean:22`): the glue from `List (List ℤ)` literals to Mathlib matrices; and for the sparse checker
  `SparseMat.toMat` (`Sparse/Defs.lean:42`, `REVIEW:` at `:38`) with `SparseCertificate.sound` (`Sparse/Soundness.lean:375`).
  Hand-typed dimensions in `S3_group` etc. (`10 7`, `54 32`, `59 42`) are tied to the data by `S*_wf` (`docs/reports/C5_audit.md` F3).
* **`BCModel` as a reading of the paper.** `BCModel n E` (`SNFCert/BC/Model.lean:149`) is `ℤ^{#symbols}` modulo the relations of
  Tschinkel–Yang–Zhang (arXiv:2112.12801 §4, the arXiv v1 of December 2021; convention: `n ≥ 1` and only symbols with `H ≠ 1`. Later versions of the
  paper keep a "trivial" sector and call the group used here the non-trivial quotient: see §4 gap 3(d) and `docs/reports/review_2026_11/10_comparacion_codex.md`, M1); every `REVIEW:` docstring in `BC/Group.lean`, `BC/Char.lean`, `BC/Model.lean` is part
  of the trusted statement (34 `REVIEW` occurrences in `SNFCert/BC/`; 162 lines with `REVIEW` in all of `SNFCert/` on 2 Dec 2026), as are the declarative forms in `BC/Declarative.lean` and
  `BC/SymbolFacts.lean:448-465` and the spec `docs/spec/bc_definition.md` §1. **No tool compares them to the paper**; this is a human
  review item (status on 2 Dec 2026: all 160 numbered entries of `docs/guide/research/review_packet.md` and all 14 rows of its appendix A carry the student's approval of the mathematical description, listed in `docs/STATUS.md` §4; that is a human reading of what each statement says, not a proof, and it does not cover the Lean proofs, the command elaborator, the data files, the `Q_p` presentation (from an unreviewed AI report) or the modular direction beyond their statements) (`docs/reports/C8_bc_audit.md` §8 lists exactly what to read by hand: (C), (V) read for *positions* not values, the
  indices and signs of β₁,β₂ in (B2), the sign of the `Θ₂` term). Theorems that rest on it: `BC2_S3`, `BC2_C2S3`, `BC2_S4`, `BC2_A5`
  (`BC/BC2S3.lean:52`, `BC/BC2C2S3.lean:93`, `BC/BC2S4.lean:79`).
  Evidence (not proof): three independent implementations agree (Lean, Julia/OSCAR oracle, the Python re-implementation
  `scripts/bc_direct_indep.py`): 23/23 values through A₆ according to STATUS §5; 11 cases run in CI via
  `scripts/third_oracle_check.py`. The older C8 checks (`scripts/audit_bc_py.py`) are separate historical evidence.
* **`GroupEnum`** (`BC/Group.lean:65`): the link between a Mathlib group and its computed multiplication table; the lists `s3els`,
  `s4els`, `c2s3els` are complete and duplicate-free (kernel-checked, `BC/Groups.lean:24-25`, `BC/GroupsS4C2S3.lean:39-40,61-62`)
  and `GroupEnum.tab_spec` (`Group.lean:187`) proves the table is the group's multiplication.

* **Lemma 5.1 and the block form of (5.2) (22 Nov 2026).** `BnOK`, `BnFree`, `RelB`/`relB`, `relCHY`, `BnQuot`, `Blk`, `lemma51`, `BCprime_strong` and `BC_strong` (`SNFCert/Roadmap/Lemma51Def.lean`, `Lemma51Maps.lean`, `Lemma51.lean`, `Lemma51Assembly.lean`; review packet entries R152–R160) are trusted statements. `RelB` is the *operational* `B_n(H)`: relations (V), (D), (B) for non-zero entries, as in the proof of Lemma 5.1 and Julia's `bn_quotient`, **not** the single-formula (B) of §3 of arXiv v1 (`docs/reports/R4_formal_roadmap.md`, E1–E2). The student approved R154 (`RelB`), R155 (`relCHY`) and R156 (`BnQuot`) on 22 Nov 2026 and R152, R153 and R157–R160 on 2 Dec 2026 (mathematical description only; the packet review as a whole is complete). Cross-check with Kontsevich–Pestun–Tschinkel (arXiv:1902.09894): `RelB` equals their case `k = 2` (hand derivation, not in Lean); their relations for `k ≥ 3` were not compared. Lemma 5.1 is stated for `H ≤ Y ≤ C_G(H)`, `H ≠ 1`, `n ≥ 1`.

## 3. NOT trusted (producers of data)

`Julia/OSCAR (untrusted) → certs/*.txt → scripts/export_snf*.py (untrusted) → SNFCert/Data/*.lean → kernel`.
Not trusted: Julia/OSCAR/GAP, `scripts/*.py`, `scripts/*.jl`, `scripts/modcert/*`, the exporters, `BC/StageGen.lean` and the
generated `SNFCert/Data/**`, `SNFCert/BC/Stage/**`; the text format of `certs/*.txt`. A wrong datum makes the kernel check fail (for the obligations of the *selected* block; a coherent certificate for a different matrix still gives a true theorem about that other matrix when `#snf_cert` is used WITHOUT `target`, see `docs/reports/GPT_audit_library.md` §1; with `#snf_cert … target <term>` (task L6, §3c) the kernel also checks that the file's matrix is the user's)
(unselected blocks of a multi-block file are not validated at all; since A5 the command lists them in an info message; policy in `docs/spec/formats.md`) (`SNFCert/NegativeTests.lean`; `SNFCert/NegativeTestsC10.lean`: 31 negative tests + `Nodup` checks; four real data mutations were rejected in
`docs/reports/C10_audit_merged.md` §7). Caveat: for `S3_group`, `S4_group`, `C2S3_group` and the `*_sparse_group` theorems the *statement
is about the matrix of the data files*, not about `BC_n(G)`; that the data matrix is the Theorem 5.2 matrix of `BC_n(G)` comes from Julia
(`docs/guide/lean/trust_map.md` T-B, T-C). For S₃, S₄, C₂×S₃, `SNFCert/Roadmap/Thm52Cross.lean` supplies matrix-to-model isomorphisms.
`SNFCert/Thm52CrossMore.lean` adds `thm52_A5_iso_BCModel`, `thm52_D5_iso_BCModel`, and
`thm52_D7_iso_BCModel` (D₅/D₇ use tables read from `data/crossmore/`). Each composes two independently computed
isomorphisms through a common group; no general identification of Julia's matrix with the model is proved.
S₅ and S₆ remain certificates of Julia's matrices only. The result table in [README.md](README.md) records all eight.
`BC2_S4_abstract`, `BC2_C2S3_abstract`, and `BC2_A5_abstract` in `SNFCert/AbstractExamples.lean` transfer the model
results to the abstract definition; S₃ is `BC2_S3_abstract_general` in `SNFCert/Roadmap/BridgeGeneral.lean`.

## 3b. The oracle path (`#bc_cert`, `#bc_auto`; task F4)

`#bc_auto group "g.txt" n 2 as T` runs *external programs at elaboration time* (Julia/OSCAR `scripts/julia/snf_oracle.jl`, or `scripts/snf_py.py`),
but **nothing they output is trusted**. What each side contributes:

| step | who | trusted? |
|---|---|---|
| the group (`GROUP 1` file) → `T.table : FinGroupTable` | Lean parser (`SNFCert/Cert/GroupFile.lean`) | no: the table is *printed in the statement* (`#print T.table`); the kernel decides `T.table.IsGroupTab` |
| the relation matrix of the model | Lean computes `relationRows` in the interpreter, then the **kernel re-computes it** (`hA`, `hm`, `hk` of `bc_table_sparse`) | no (untrusted evaluation, kernel re-checks) |
| the SNF `U, V, D, Uinv, Vinv` | Julia/OSCAR or Python, read from the cache or the process | **no**: the kernel checks `U·A = T`, `T·V = D`, `U·Uinv = 1`, `V·Vinv = 1` |
| `f`, `L` in the statement | read off `D` by the elaborator | no: the kernel checks them against `D` |
| the cache (`.lake/snfcert-cache`, `tests/golden/cache`) | a file | no: re-verified on every use; the `.in` file is compared byte for byte, a mismatching entry is ignored. A fresh producer output goes to a temporary file; **only after** the same checks (pre-check + kernel) accepted it, Lean writes the *validated text itself* (not the producer's file, which a leftover descendant could still modify) to a fresh file and renames that into the cache, `.cert` then `.in`; the two renames are **not one transaction** (if the second fails the new `.cert` is already in place, the entry stays invisible since a hit needs a matching `.in`, and every use re-verifies; A6, audit 2) (task A2; before A2 a rejected certificate was persisted and every later run failed on it until the cache was deleted by hand — an availability bug, never a false theorem) |

The statement of `T` is `Nonempty (BCModel n (FinGroupTable.enum T.table T.isGroup) ≃+ (Fin f → ℤ) × Π i : Fin L.length, ZMod (L.get i))`: the group comes from the
user's file, `n` from the command; the oracle chooses only `f` and `L`, which the kernel proves to be the invariants of the model. A lying or missing oracle makes the
command fail (and leaves no declaration); it cannot make a false theorem. Trusted additionally (statements to review): `FinGroupTable.IsGroupTab`, `bc_table_sparse` /
`bc_table_dense` (`SNFCert/Lib/BCCert.lean`, `REVIEW:` docstrings) and everything in §2. Not covered: that the printed table is the group you meant (read the statement),
independence of the matrix/certificate from the element order (gap 2; the group is independent up to isomorphism), and the `check` mode guarantee is a property of the command's code (it does not start any process; tested by
`SNFCert/Lib/TestBCCmd.lean` with a deliberately missing producer), not a sandbox.
Producers run with a wall-clock limit (`snfCert.oracleTimeoutSec`, default 600 s, 0 = none); on expiry the process group is killed (SIGTERM, then SIGKILL) and the producer counts as failed. Since A6 the limit covers the producer's exit **and** EOF on its stdout/stderr (before: a descendant holding the pipes after the parent exited delayed the command for the descendant's whole lifetime, measured 6 s with a 1 s limit). Exception that remains: a descendant that leaves the process group (`setsid`/`setpgid`) while holding the pipes survives the SIGKILL; we stop waiting for the pipes after one more grace period and still report the time-out, but that process is not killed. This is a robustness measure, not a sandbox: a producer can still read and write anything the user can (`docs/reports/A2_cache_validate.md`).
The Julia `certify.jl` (Theorem 5.2 matrices) is a *separate* path: its matrix is not the model's matrix and cannot be used with `#bc_cert`.

## 3c. Target matrix (`#snf_cert … target <term>`, task L6) and strict mode

Closes the P1 gap «the file decides the matrix». With `target t` (`t : Matrix (Fin m) (Fin n) ℤ`, or a dense `List (List ℤ)` with `WF m n`) the user's term is an *argument* of the
lemma (`sparse_group_target`, `dense_group_target`, `sparse_group_list`, `dense_group_list`, `SNFCert/Cert/Target.lean`, `REVIEW:` docstrings), the file's `A` is only a witness, and the kernel proves
`SparseMat.toMat m n A = t` (resp. `toMat m n A = t`) entry by entry plus the exact shape of `A`; the theorem is stated about `t`. The elaborator-side evaluation of `t`
(`Lean.Kernel.whnf`, only used for the readable message naming the first differing entry) is untrusted; `snfCert.precheck false` only skips the elaborator-side *comparison* with the file and some warnings — the evaluation itself still runs (it determines the shape of a list target; a list target that cannot be evaluated is rejected even then, A6 MEASURED), so it does not make a heavy target cheaper. The kernel check is not optional.
Since A6 (audit 2) the elaborated target must not depend on any axiom other than `propext`, `Classical.choice`, `Quot.sound` (`sorryAx`, a user `axiom`, `Lean.ofReduceBool`, … are rejected by `checkTargetAxioms`, also via a `def`, also with `precheck false`; `SNFCert/Cert/TestTarget.lean` §5). This guard is elaborator code (not a kernel check): the theorem's `#print axioms` remains the ground truth. Before A6 a target such as `(fun _ : True => Rm) injected` put `injected` into the theorem's axioms.
Trusted additionally: that `t` is the matrix you mean (read the statement: `#check` prints it), and `toMat` / `SparseMat.toMat` (§2). Still not covered: that `t` is the relation matrix of any group `BC_n(G)`
(use `#bc_cert`/`#bc_auto`, where the matrix comes from the model, §3b).
`strict` additionally makes the kernel check `SmithDiag d` (`d₀ ∣ d₁ ∣ …`, all `≥ 0`) and strengthens the conclusion to `… ∧ List.IsChain (· ∣ ·) T`, so the cyclic factors satisfy the Smith divisibility chain (uniqueness is not proved here);
without `strict` it is only *a* list of cyclic factors (audit §1 «diagonalización frente a SNF»). Report: `docs/reports/L6_target_matrix.md`.

## 3d. What each command guarantees (one table; task A5)

Labels: **READ** = I read the code at the cited place; **MEASURED** = a test that is pinned in the tree. Statements are shown schematically; the exact
term is the one printed by `#check`. `T` below is the list of `|dⱼ| > 1`, `f` the number of zero diagonal entries (`freeRank`, `torsionInvariants`).

| command | (a) the generated theorem says | (b) the kernel checks | (c) NOT checked / still trusted | (d) where |
|---|---|---|---|---|
| `#snf_cert "F" [block B]` (sparse, default) | `Nonempty (Coker (SparseMat.toMat m n A) ≃+ (Fin f → ℤ) × Π i, ZMod T[i])`, with `A` = the matrix **of the file** | shape of the sparse data, `U·A = T'`, `T'·V = diag d`, `U·Uinv = 1`, `V·Vinv = 1`, `f` and `T` against `d` | that `A` is the matrix you meant (the file chooses it; a coherent certificate of another matrix gives a true theorem about that other matrix); which block of a multi-block file is used (selection by title prefix / index; the other blocks are **not read for validity**, the command lists them in an info message, A5); the title line is not a premise (`S_999 n=999` is accepted); `Uinv`/`Vinv` absent are computed by the elaborator but re-checked; whether Lake tracks `F` as a build input depends on the project (note (iii) below) | `Cert/Cmd.lean:374` (syntax), `Cert/Lemmas.lean:32` (`sparse_group`), `Cert/Parse.lean:217` (selection); `docs/reports/L1_snf_cert_cmd.md`; `SNFCert/Cert/TestEdge.lean` (MEASURED) |
| `#snf_cert … dense` | same with `Coker (toMat m n A)` (Mathlib matrices) | `U·A·V = D`, `U·Uinv = 1`, `V·Vinv = 1`, `D` diagonal (`IsDiagRect`), `f`, `T` against `D` | same as above; `toMat` pads/truncates a ragged list (the parser rejects ragged rows, so only the file is exposed to this) | `Cert/Lemmas.lean:49` (`dense_group`), `Checker.lean:22` (`toMat`) |
| `#snf_cert … target t` | `Coker t ≃+ …` for the **user's** `t : Matrix (Fin m) (Fin n) ℤ` (or `Coker (toMat m n t)` for a dense `List (List ℤ)`); the file's `A` does not occur in the statement | all of the above **and** `toMat A = t` entry by entry plus the exact shape of `A` (resp. `m` rows of `n` entries of `t`) | that `t` is the matrix you mean (read `#check`); that `t` is the relation matrix of some `BC_n(G)`; the elaborator-side evaluation of `t` is untrusted and produces the message / the shape of a list target (`precheck false` skips only the comparison and some warnings, **not** the evaluation); since A6 a target depending on axioms other than `propext`/`Classical.choice`/`Quot.sound` (e.g. `sorryAx`, a user axiom) is rejected by an elaborator-side guard (not a kernel check; before A6 such a target was accepted and its axioms appeared in the theorem); a dense **list** target cannot express `0 × n` (its shape is read from the list), use a `Matrix` target (MEASURED, `TestEdge`) | `Cert/Target.lean:75,92,108,123`; `Cert/Cmd.lean` `elabTarget`/`checkTarget`; `docs/reports/L6_target_matrix.md`; `TestTarget.lean` |
| `#snf_cert … strict` (with or without `target`) | the conclusion above `∧ List.IsChain (· ∣ ·) T` | additionally `SmithDiag d` (`d₀ ∣ d₁ ∣ …`, all `≥ 0`) | without `strict`, `T` is only *a* list of cyclic factors (not the canonical invariant factors); with it, uniqueness of Smith normal form is **not** proved in Lean here | `Cert/Target.lean:65` (`strictify`); `L6_target_matrix.md` |
| `#bc_cert group "G" n k cert "C" [dense]` | `Nonempty (BCModel k (FinGroupTable.enum T.table T.isGroup) ≃+ (Fin f → ℤ) × Π i, ZMod L[i])` plus `T.table` (the file's table) and `T.isGroup`; the file's `A` is not in the statement | `T.table.IsGroupTab`; `|relationRows| = m`, `|symbols| = k'`; **`A = denseRows (relationRows k)` computed by the model itself**; the SNF identities; `f`, `L` | that `BCModel` is the paper's `BC_n(G)` (§2, §4 gaps 1–4); that the table is the group you *named* (a valid table of another group passes; only the table is the input); `n = 0` is outside the specification (`BCModel 0 E` is trivial; the command does not forbid it, READ, untested); the certificate file must contain exactly one block (`parseCert … none`), so block selection does not arise; matrix/certificate independence from element order (gap 2); Lake tracks the `.group`/`.cert` files only where the project declares them (note (iii)) | `Lib/BCCert.lean:49,64,285` (`bc_table_*`, syntax), `Lib/BCGeneric.lean:44`; `F4_bc_cert_auto.md` |
| `#bc_auto group "G" n k [via …] [check]` | same theorem as `#bc_cert`; the certificate comes from the cache or from an external producer | same checks; the cache entry's `.in` file is compared byte for byte (by IO code in the elaborator, **not** by the kernel); a fresh producer output is installed in the cache only after pre-check + kernel accepted it, and what is installed is the validated text written by Lean, not the producer's file (A2, A6) | all of the `#bc_cert` column; the producer is an external process run with a wall-clock limit (which covers its pipes since A6; a descendant that leaves the process group while holding the pipes is not killed), **not a sandbox**; the cache is not transactional: two renames, a failure between them can leave a new `.cert` next to an old `.in` (harmless, re-verified); in `check` mode no process is started (a property of the command's code, tested with a missing producer, not a sandbox); cache files: see note (iii) | `Lib/BCAuto.lean:186,244`; §3b above; `docs/reports/A2_cache_validate.md` |
| `bc_of_check` / `bc_of_sparse_check` (+ `_inv`) | `Nonempty (BCModel n E ≃+ (Fin f → ℤ) × Π i, ZMod L[i])` for **any** `GroupEnum E` | **hypotheses** the caller must discharge: `hm`, `hk` (sizes), `hA` (`c.A` = the model's relation matrix), `c.check = true` | everything that is not a hypothesis: `E` is a correct enumeration of the intended group (`GroupEnum`, §2); the theorem holds for every `n` (there is no `n ≥ 1` hypothesis); only its reading as the paper's `BC_n(G)` is restricted to `n ≥ 1` by the specification (`BCModel 0 E` is trivial); `G : Type` only | `Lib/BCGeneric.lean:30-90` (REVIEW docstring) |
| plain `decide +kernel` instances (`BC2_S3`, `BC2_C2S3`, `BC2_S4`, `BC2_A5`, `S3_group`, …) | `Nonempty (BCModel 2 s3E ≃+ ZMod 2)` etc. for the **Mathlib** group (`Equiv.Perm (Fin 3)`, …); `S*_group` are about the matrix of a generated data file | the whole chain by `decide +kernel` on generated data (`Data/**`, `BC/Stage**`) glued by `PresentedGroup.equiv_of_check`; no tactic trust beyond the kernel | generated modules are untrusted producers but their output is re-checked; `BCModel` as a reading of the paper is inherited (§4 gaps 3–4); completeness of the subgroup and character enumerations is proved in general since B3/B4 (§4 gap 1) but the instance theorems do not use it; `S*_group` do **not** say the matrix is the one of `BC_n(G)` (only the `BC2_*` do) | `BC/BC2S3.lean:52`, `BC/BC2C2S3.lean:93`, `BC/BC2S4.lean:79`, `BC/BC2A5.lean:74`; `Instances.lean` |

Across all rows: (i) the kernel certifies the cokernel of **the matrix the statement names**, never anything about how it was produced; (ii) "a corrupted file never yields a false theorem" means exactly: the obligations of the
*selected block* are checked, the statement is about the matrix of the file unless `target` is used; (iii) Lake only knows that a certificate/group/cache file is an input where the project says so. In **this** repository the files are declared (`input_file`/`input_dir` + `needs` in `lakefile.toml`), and two CI gates check it ("data-file deps (static)", "lake data-file rebuild test": changing one byte of a data file rebuilds the importing module). A third-party project that uses the commands on its own files must declare them itself; otherwise editing a file does not trigger a rebuild and a stale `.olean` keeps the old theorem (`docs/reports/F4_bc_cert_auto.md` describes the situation before the inputs were declared); (iv) any `target` term is part of the generated theorem: since A6 the command rejects targets depending on axioms other than the three standard ones, but that guard is elaborator code, so for a final theorem check `#print axioms`; (v) `maxHeartbeats 0` in generated data files and elaboration-time evaluation (`Lean.Kernel.whnf`, the interpreter) are used only to produce terms or messages, never as proof.

## 4. Open gaps (stated, not closed)

1. **Completeness of the enumeration of subgroups and characters — proved in general since B3/B4** (characters: `chars_bridge`/`toCircle_surjective`, with `D` = exponent of `G`; subgroups: `subgroups_complete`, `mem_subgroups_iff`, `SNFCert/Roadmap/SubgroupBridge.lean`; `chars_bridge` in `SNFCert/Roadmap/CharBridge.lean`; `docs/reports/B3_char_bridge.md`, `B4_subgroups.md`). Older statements («`subgroups_spec` and `symbol_spec` only prove that what was found *is* a subgroup/character», `docs/reports/C9_bc_foundations.md`, `trust_map.md` T-D item 1) are superseded. What remains of this gap: the assembled model-level statements for the *concrete* instances do not use these theorems (they use finite kernel checks), the remaining reading-of-the-paper obligation in gap 3. Transport of restriction and conjugation is now part of the general bridge (B6b); it is not an open completeness gap.
2. **Independence of `GroupEnum`'s element order.** As an abstract isomorphism of groups this now follows from the general bridge (`BCModel_enum_independent`, B6c: two enumerations of the same Lean group present isomorphic groups); independence of the matrices/certificates is not claimed. Before B6c: not attempted (`docs/reports/C9_bc_foundations.md` T4, §"T4 — independence of the
   `GroupEnum` order"); only empirical evidence (`SNFCert/BC/AuditC8.lean`, C8).
3. **Theorem 5.2 ↔ `BCModel` bridge — proved in general (B6c), with the caveats below.** For **every** `E : GroupEnum G` and every `n`,
   `bridge_general : Nonempty ((FreeSym G n ⧸ relBC true) ≃+ BCModel n E)` (`SNFCert/Roadmap/BridgeGeneral.lean`; `docs/reports/B6c_assembly.md`): R7's abstract `BC_n(G)`
   (symbols with Mathlib subgroups and Circle-valued characters; relations (C), (V), (4.1), (4.2) with `Θ₂`) is isomorphic to the executable model, and with R7's `theorem52`
   `bridge_general_prime : Nonempty (BCModel n E ≃+ (FreeSym G n ⧸ relBC false))`. The chain is B3 (characters) + B4 (subgroups) + B6a (symbols) + B6b-1/B6b-2 (relations) + B6c (assembly).
   **Still not covered:** (a) whether R7's formalisation of the paper (`Thm52Sym/Rel/Conj.lean`, `REVIEW:` docstrings) reads the paper correctly (the student approved the mathematical description of those statements on 2 Dec 2026, entries R121–R129; that is a human reading, not a proof); (b) `theorem52` is R7's own theorem; (c) the theorem is about the Lean type `G` of the `GroupEnum`
   (for groups read from external files the intended group is not checked); (d) `n = 0` is true but is not a statement about the paper (spec: `n ≥ 1`): the Lean quotient is `0` for `n = 0`, whereas the paper sets degree zero apart (the student decided on 28 Nov 2026 to leave `n = 0` out of scope). **Version of the paper:** the object is the group of arXiv:2112.12801 (December 2021) in positive degree, where symbols with trivial `H` do not occur. The May 2022 and January 2024 PDFs identified above keep a trivial sector, free on conjugacy classes of subgroups `Y`, and the group here is its quotient `BC_n(G)^nontriv`; a finite answer such as `BC₂(S₃) = ℤ/2` must not be announced as the full group of that later version; (e) the exported certificates (`Data/*.lean`, `*_group` instances) are tied to the model by their own per-group
   checks, not by `bridge_general`; (f) the older note that `Thm52Cross`/`PsiS3` prove only abstract isomorphisms for S₃, S₄, C₂×S₃ is now superseded for the link model ↔ abstract: any model isomorphism transfers to the abstract group (`abstract_of_model`).
4. **Model conventions and historical test caveats** (`docs/reports/C8_bc_audit.md`): F1 `Θ₂` barely exercised by the oracle table; F2 `colOf` (`Model.lean:82`) maps a
   non-symbol to column `#symbols`, which `relMatrix` ignores (never triggered; controlled by `rowsInRangeOK` for the concrete groups);
   F3 (V) is read for positions; that `lexLt` is a strict total order is proved since B4 (`lexLt_asymm/trans/tricho`, `SNFCert/Roadmap/SubgroupBridge.lean`; this sentence said «assumed» before, fixed by task Docs-B6).
5. **Modular certificates** (`SNFCert/Modular/*`): format soundness is proved; that `R` is the relation matrix of `B_n(𝔽_p^r)` is validated
   numerically only, and Norton's criterion is proved (R6) and, since R8, stated for explicit matrices (`Modular/NortonMat`, `NortonChain`) and kernel-checked on the small instances `(2,2,2)` and `(3,2,2)` (`docs/reports/R8_modular_next.md` §0 items 1–3); the match of `R` with `B_n(𝔽_p^r)` itself is still validated numerically only, and larger instances (e.g. `(3,2,3)`) are not done.
6. **Scale.** The kernel is the limit. Since R9, `BC₂(A₅) ≅ (ℤ/2)³` is proved for `BCModel 2 a5E` (`SNFCert/BC/BC2A5.lean`), i.e. from the *executable model*, so it inherits gaps 1–4 above; the generic `#bc_cert` path stops at group order ≈ 12 (`docs/reports/F4_bc_cert_auto.md`). S₅ and S₆ have matrix certificates, but no link to `BCModel`.

7. **Mathematics not done.** Lemma 5.1 and the strong form of (5.2) are proved in the abstract since 22 Nov 2026 (`lemma51`, `BCprime_strong`, `BC_strong`), with the operational `B_n(H)` that the student approved (R154–R156). Still open: identifying, for any group, Julia's block matrices (classes `[H,Y]`, stabilizers and their action on `Ĥ`) with the quotients `B_n(H)/(C_{(H,Y)})`, which is why S₅ and S₆ stay matrix-only; whether the relations with `k ≥ 3` of Kontsevich–Pestun–Tschinkel change `B_n(H)`; and the student's review of R152, R153, R157–R160.
   `theorem52` proves BC ≅ BC′ and `BCprime_decomp` the decomposition by classes. The general
   formula for `BC₂(D_p)`, the rest of the §6 table, Proposition 6.2, (6.1), and the ring structure are not proved.
   `SNFCert/DpCerts/` certifies the presentation `Q_p` for `p ∈ {5,7,11,13,17,19,23,29,31}`, not the general dihedral formula.
8. **Invariant factors.** `strict` checks the divisibility chain, not uniqueness (the student decided on 28 Nov 2026 to keep it so and to state the difference). Degree zero and the 2022/2024 trivial
   sector are outside the paper convention above. See STATUS §4 for the canonical list.

## 5. Checks you can re-run

```
bash scripts/ci.sh        # all 15 gates listed below
```
Exact names from `scripts/ci.sh`:

1. `lake build`
2. `forbidden tokens`
3. `axioms gate`
4. `python suites`
5. `certificate audit (independent, exact)`
6. `layer check`
7. `review packet coverage`
8. `third oracle (direct definition, Python)`
9. `data-file deps (static)`
10. `bc_auto producer/cache tests`
11. `target-axiom test`
12. `kernel-off test`
13. `downstream project`
14. `downstream gate negative test`
15. `lake data-file rebuild test`

The kernel-off test checks command refusal under disabled kernel checking. The downstream project tests an external
consumer; its negative test makes sure a broken consumer fails the gate. The final gate checks actual rebuilds on
data-file changes. The third oracle is independent numerical evidence (§2), not a Lean proof.

The axioms gate (`scripts/axioms_gate.py`) reads the output of the audit files (`SNFCert/Axioms.lean`, `ci/AxiomsExtra.lean`) and of the build, and fails if a
listed declaration depends on anything other than `propext, Classical.choice, Quot.sound`, or if a `#print axioms` record cannot be parsed (before 11 Nov 2026 a list
that Lean wrapped over several lines was silently skipped). Declarations with a *subset* of the three axioms are allowed (12 on 11 Nov 2026 and on 2 Dec 2026, of 248 audited).
Limits: the gate audits the declarations that are **listed**, not every declaration of the project; the token gate is a textual `grep`. Neither replaces `#print axioms` on the theorem you use.
