# Report L3/L4 — spikes S3 (group input by Cayley table) and S4 (generic `bc_of_check`)

Branch `claude/adoring-goodall-3xpeqz`. Written by Claude (AI-assisted; the `REVIEW:` statements below are for the student to
approve, decision D-L2). Design: `docs/design/library.md` §4.1, §5, §8; `docs/design/decisions.md` (D-L3: `BCModel`, `GroupEnum`,
every `REVIEW:` definition and every existing statement are **unchanged**; all new code is in new files under `SNFCert/Lib/`, not
imported by the root, no `lakefile.toml` edit).

## Summary (10 lines)
1. `SNFCert/Lib/GroupTab.lean`: `FinGroupTable` (size, rows of the Cayley table, identity index), the `Prop` `IsGroupTab`, a `Decidable`
   instance (kernel-evaluated `Bool` `check`, proved equivalent), a genuine Mathlib `Group` on `Carrier T hT`, and `enum T hT : GroupEnum (Carrier T hT)`.
2. Completeness / no-duplicates of `enum` are proved **once** (`List.finRange`), no `decide` per group; `enum_tab : (enum T hT).tab = T.toGTab` proves the model
   computes exactly the user's table.
3. `SNFCert/Lib/BCGeneric.lean`: `bc_of_check` (dense `Certificate`), `bc_of_sparse_check` (sparse), `bc_of_data` (generated `List (List ℤ)` data, four
   conjuncts separate), `bc_zmod_of_data` / `bc_int_of_data`, and table versions `bc_*_of_table_data`. Proof = `PresentedGroup.equiv_of_check` + size bookkeeping.
4. `SNFCert/Lib/Examples.lean`: `BC₂(S₃) ≃ ℤ/2` from the generic theorem for `s3E` **and** for the group built from the table `tabS3` (data file: only the existing
   `SNFCert/Data/BCModelS3.lean`); `BC₂(C₃) ≃ ℤ` for `c3E` and for a table (new generated data `SNFCert/Lib/Data/BCModelC3.lean`: A is 4×5, free rank 1, no torsion).
5. `SNFCert/Lib/GroupTabTests.lean`: S₃, S₄ and ℤ/3 accepted; non-associative table, table without inverses, wrong identity, out-of-range entry, ragged table,
   missing row, wrong size all rejected by `decide +kernel`. `Examples.lean` has negative tests for the data (corrupted `A`, wrong shape, wrong free rank).
6. Axioms of everything: `propext, Classical.choice, Quot.sound` (`#print axioms` at the end of each file). No `sorry`, no `native_decide`, no new axiom.
7. Limit: the brute-force `IsGroupTab` check is practical to |G| = 48 (≈ 28 s kernel, +3 GB); **|G| = 120 (S₅) was killed for memory** on this 15 GB box.
8. Not done: a generator-based (Light-type) fast soundness check for large tables; independence of `BCModel` from the table order; relating `FinGroupTable.IsGroupTab` to
   `SNFCert.BC.GTab.IsGroupTab` (C9). See "What I could not do".
9. Build: `lake build SNFCert.Lib.Examples` after `lake build SNFCert.Lib.GroupTab` etc.; single files via `lake env lean SNFCert/Lib/X.lean`.
10. Everything the student must review carries a `REVIEW:` docstring.

## Exact statements (all in `namespace SNFCert.Lib`)
```lean
structure FinGroupTable where  size : ℕ;  rows : List (List ℕ);  one : ℕ      -- rows[i][j] = index of i*j

structure FinGroupTable.IsGroupTab (T : FinGroupTable) : Prop where
  rows_length : T.rows.length = T.size
  row_length  : ∀ r ∈ T.rows, r.length = T.size
  entry_lt    : ∀ i j, i < T.size → j < T.size → T.mul i j < T.size            -- closure
  one_lt      : T.one < T.size
  one_mul     : ∀ x, x < T.size → T.mul T.one x = x
  mul_one     : ∀ x, x < T.size → T.mul x T.one = x
  inv         : ∀ x, x < T.size → ∃ y, y < T.size ∧ T.mul y x = T.one
  assoc       : ∀ a b c, a < T.size → b < T.size → c < T.size → T.mul (T.mul a b) c = T.mul a (T.mul b c)

theorem FinGroupTable.check_iff (T) : T.check = true ↔ T.IsGroupTab
instance (T : FinGroupTable) : Decidable T.IsGroupTab
structure FinGroupTable.Carrier (T) (_hT : T.IsGroupTab) where idx : Fin T.size
noncomputable instance : Group (Carrier T hT)          -- Group.ofLeftAxioms; (a*b).idx = T.mul a.idx b.idx by rfl
def FinGroupTable.enum (T) (hT) : GroupEnum (Carrier T hT)   -- els = (List.finRange T.size).map Carrier.mk
theorem FinGroupTable.enum_tab (T) (hT) : (enum T hT).tab = T.toGTab

theorem bc_of_check {G} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ) {m k : ℕ}
    (hm : (E.tab.relationRows n).length = m) (hk : (E.tab.symbols n).length = k)
    (c : Certificate m k) (hA : c.A = toMat m k (denseRows k (E.tab.relationRows n))) (h : c.check = true) :
    Nonempty (BCModel n E ≃+ (Fin (freeRank (diagEntry c.D)) → ℤ) ×
      Π i : Fin (torsionInvariants (diagEntry c.D)).length, ZMod ((torsionInvariants (diagEntry c.D)).get i))
theorem bc_of_data (E n hm hk) (A U V D Ui Vi : List (List ℤ)) (hA : denseRows k (E.tab.relationRows n) = A)
    (hUAV : toMat m m U * toMat m k A * toMat k k V = toMat m k D) (hUUi : toMat m m U * toMat m m Ui = 1)
    (hVVi : toMat k k V * toMat k k Vi = 1) (hD : IsDiagRect (toMat m k D)) :
    Nonempty (BCModel n E ≃+ (Fin (freeRank (diagEntry (toMat m k D))) → ℤ) × Π i : Fin (torsionInvariants (diagEntry (toMat m k D))).length, ZMod …)
theorem bc_zmod_of_data … (d) (hinv : freeRank … = 0 ∧ torsionInvariants … = [d]) : Nonempty (BCModel n E ≃+ ZMod d)
theorem bc_int_of_data  … (hinv : freeRank … = 1 ∧ torsionInvariants … = [])  : Nonempty (BCModel n E ≃+ ℤ)
theorem bc_of_sparse_check … (c : Sparse.SparseCertificate m k) (hA : SparseMat.toDense m k c.A = denseRows k rows) (h : c.check = true) : …
theorem bc_{of,zmod,int}_of_table_data (T) (hT) …            -- same for BCModel n (enum T hT), hypotheses stated for T.toGTab
```
Re-derivation of `BC2_S3` (`Examples.lean`, no ad hoc proof file):
```lean
theorem BC2_S3_generic : Nonempty (BCModel 2 s3E ≃+ ZMod 2) :=
  bc_zmod_of_data s3E 2 S3_shape.1 S3_shape.2 Data.BCModelS3.A … Data.BCModelS3.Vinv
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel)
theorem BC2_S3_table : Nonempty (BCModel 2 (FinGroupTable.enum tabS3 tabS3_group) ≃+ ZMod 2)   -- tabS3_group : tabS3.IsGroupTab := by decide +kernel
```
What the user still proves per group (by `decide +kernel`, data only): the two sizes (`S3_shape`), `denseRows … = A`, three matrix identities, `IsDiagRect`, and the
invariants `(f, L)`. What is no longer per group: the `PresentedGroup` bookkeeping, `key`, the `Certificate` assembly, the completeness/no-duplicates of the enumeration (table route).

## Timings (this box: 4 cores, 15 GB, file-backed Mathlib pages make every Lean process ≈ 6.5 GB RSS before any work; wall clock includes ≈ 5.5 s of `import Mathlib`)
`decide +kernel` of `tab.IsGroupTab` (brute force, associativity via row-wise Braun-tree lookups, `O(size³ log size)`; profiler "type checking took"):

| table | \|G\| | kernel time | peak RSS (baseline 6.5 GB) |
|---|---|---|---|
| S₃ | 6 | < 0.1 s | 6.5 GB |
| S₄ | 24 | ≈ 4 s | 7.0 GB |
| S₄×C₂ | 48 | ≈ 27–31 s (65 s before the Braun-tree lookup, which is why it is there) | 9.7 GB |
| S₅ | 120 | **not reached: killed (exit 137) at 13.2 GB after 138 s** in `checkAssoc` alone; `checkInv` alone: 68 s, 12 GB | – |

Parts at |G| = 48 (profiled one by one): shape 0.6 s, identity 0.7 s, inverses 3.8 s, associativity ≈ 33 s ⇒ associativity dominates. Largest practical size here (brute force): **|G| ≈ 48**;
24 is comfortable. The kernel's per-step cost and memory (no sharing of intermediate `getD` results) are the limit, not the algorithm's count of operations; the same phenomenon is documented in C1/R1.
Other timings: `Examples.lean` (4 theorems, 4 negatives, S₃/C₃ via `Perm`/`ZMod` groups and via tables) 27 s wall; `GroupTabTests.lean` 11 s wall.
The table route does not slow the model down: by `enum_tab` the kernel computes `relationRows` from the table literal, not `idxOf (a*b)`.

## What I could not do / limits (honest)
* **|G| = 120**: the brute-force decision procedure does not fit in memory here. A sound fast check is possible (Light's associativity test: `(x y) g = x (y g)` for `g` in a generating set `S`
  plus a proof that `S` generates by right multiplication from `one`; `O(size²·|S|)` instead of `O(size³)`; soundness-only, so the `Decidable` instance stays as is, and generators come free from GAP/OSCAR).
  I designed but did **not** implement it (time-box). Until then tables of order > 48 are not practical.
* The group of a table is the *abstract* group defined by the table; I do not prove it isomorphic to `Perm (Fin 3)` etc. (not needed: the model only sees the table; the S₃-from-table
  theorem is a statement about `Carrier tabS3 _`).
* Independence of `BCModel n E` from the order of `E` (C9 T4) is still not proved; the same table in another order is a different `FinGroupTable`.
* `FinGroupTable.IsGroupTab` is a new, stronger, user-facing notion; it is not formally related to the C9 structure `SNFCert.BC.GTab.IsGroupTab` (which is implied: trivial but not written).
* `Inv` on `Carrier` is `Classical.choose` (never evaluated); hence `instGroup` depends on `Classical.choice` (allowed).
* Not tested: the sparse variant `bc_of_sparse_check` compiles but no concrete instance uses it (no sparse BC-model data in the repo); `bc_of_check` (dense `Certificate`) likewise only through `bc_of_data`.
* The C₃ data were produced with the repo's own pipeline (`Dump.lean C3 2 matrix` → `scripts/snf_py.py` → `scripts/export_snf.py`); the file lives under `SNFCert/Lib/Data/`, not `SNFCert/Data/`, to stay inside `SNFCert/Lib/`.
  The scripts are untrusted; the kernel re-checks. Cayley tables come from `SNFCert/Lib/scripts/gen_tables.py` (untrusted; `IsGroupTab` re-checks; the S₃ table equals `s3E.tab.tab` — checked with `#eval`).

## How to reproduce
```bash
lake build SNFCert.Lib.Examples          # builds GroupTab, BCGeneric, Data.BCModelC3, Examples
lake env lean SNFCert/Lib/GroupTabTests.lean
python3 SNFCert/Lib/scripts/gen_tables.py S4xC2 > tab.part    # then wrap in a file importing SNFCert.Lib.GroupTab and `decide +kernel`
```
