import SNFCert.BC.Model
import SNFCert.Sparse.Bridge
import SNFCert.Lib.GroupTab

/-!
# Library spike S4 (task L4): the generic theorem `bc_of_check`

Until now every group needed a hand-written file (`SNFCert/BC/BC2S3.lean`): data `denseRows … = Data.A`, four
`decide +kernel` conjuncts, `Certificate.check`, the `torsionInvariants` computation, the `PresentedGroup` size
bookkeeping and an ad hoc `key` lemma.  Here the *proof* is done once:

| theorem | for | hypotheses the user proves (by `decide +kernel` on data) |
|---|---|---|
| `bc_of_check`          | any `GroupEnum E`, any `n`, a dense `Certificate m k`      | `c.A = toMat m k (denseRows k rows)`, `c.check = true` |
| `bc_of_sparse_check`   | the same with a `SparseCertificate m k`                    | `toDense c.A = denseRows k rows`, `c.check = true` |
| `bc_of_data`           | the same, with the data as `List (List ℤ)` literals        | `denseRows k rows = A`, `U A V = D`, `U Uinv = 1`, `V Vinv = 1`, `D` diagonal (separately: faster) |
| `bc_of_table_data`     | a Cayley table `T` with `T.IsGroupTab` (`GroupTab.lean`)  | same, with `rows` computed from `T.toGTab` |

`*_inv` variants state the result with numerals `f`, `L` (free rank, torsion list) instead of expressions in `D`.

The conclusion is about `BCModel n E`, the `REVIEW:` definition of `SNFCert/BC/Model.lean` (unchanged).
Nothing existing is modified.
-/

open Matrix SNFCert SNFCert.BC

namespace SNFCert.Lib

/-! ## The generic theorem for a dense certificate -/

/-- **REVIEW (generic `bc_of_check`).**  Let `E` enumerate a finite group `G`, `n : ℕ`, and let `c` be a dense
SNF certificate for an `m × k` matrix.
* `hm`, `hk` : the numbers `m`, `k` are the number of relations and of symbols that the model computes
  (`relationRows`, `symbols`), exactly as in `BC2S3.lean` (`S3_shape`); proved by `decide +kernel` for concrete groups;
* `hA`       : the matrix `c.A` **is** the relation matrix computed by the model, entry by entry
  (`denseRows k rows` is the dense list of the sparse rows; `toMat` reads the list as a matrix);
* `h`        : `c.check = true` (`U A V = D`, `U Uinv = 1`, `V Vinv = 1`, `D` diagonal — `Checker.lean`, unchanged).
**Scope:** the specification (`docs/spec/bc_definition.md`, line 10) covers `n ≥ 1` only.  The theorem is stated for every `n : ℕ`
because the proof is uniform, but for `n = 0` the model has no symbols (`symbolsOfH` uses `List.range n`), so `BCModel 0 E` is trivial and
does **not** represent the paper's `BC₀(G)` (audit `docs/reports/GPT_audit_library_PARTIAL.md`; the graded convention is not modelled).
Conclusion: `BC_n(G)` (= `BCModel n E`) is isomorphic to `ℤ^f × Π ℤ/dᵢ` where `f = freeRank (diagEntry D)` and
`d = torsionInvariants (diagEntry D)` are read off the diagonal of `D`.  Proof: `PresentedGroup.equiv_of_check`
(which applies `Certificate.sound`) and the size bookkeeping `PresentedGroup.nonempty_equiv_congr`; no per-group argument. -/
theorem bc_of_check {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ) {m k : ℕ}
    (hm : (E.tab.relationRows n).length = m) (hk : (E.tab.symbols n).length = k)
    (c : Certificate m k) (hA : c.A = toMat m k (denseRows k (E.tab.relationRows n)))
    (h : c.check = true) :
    Nonempty (BCModel n E ≃+ (Fin (freeRank (diagEntry c.D)) → ℤ) ×
      Π i : Fin (torsionInvariants (diagEntry c.D)).length,
        ZMod ((torsionInvariants (diagEntry c.D)).get i)) := by
  have hA' : c.A = relMatrix m k (E.tab.relationRows n) := by rw [hA, relMatrix_eq_toMat]
  exact PresentedGroup.nonempty_equiv_congr hm hk _ (PresentedGroup.equiv_of_check _ c hA' h)

/-- `bc_of_check` with the free rank and the torsion list given as explicit values `f`, `L`. -/
theorem bc_of_check_inv {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ) {m k : ℕ}
    (hm : (E.tab.relationRows n).length = m) (hk : (E.tab.symbols n).length = k)
    (c : Certificate m k) (hA : c.A = toMat m k (denseRows k (E.tab.relationRows n)))
    (h : c.check = true) (f : ℕ) (L : List ℕ)
    (hf : freeRank (diagEntry c.D) = f) (hL : torsionInvariants (diagEntry c.D) = L) :
    Nonempty (BCModel n E ≃+ (Fin f → ℤ) × Π i : Fin L.length, ZMod (L.get i)) := by
  subst hf hL
  exact bc_of_check E n hm hk c hA h

/-! ## The same for the sparse checker -/

/-- **`bc_of_check` for a sparse certificate** (`SNFCert.Sparse.SparseCertificate`, the fast checker of task C1).
`hA` says that the dense view of the sparse `A` is the dense relation matrix of the model. -/
theorem bc_of_sparse_check {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ) {m k : ℕ}
    (hm : (E.tab.relationRows n).length = m) (hk : (E.tab.symbols n).length = k)
    (c : Sparse.SparseCertificate m k)
    (hA : Sparse.SparseMat.toDense m k c.A = denseRows k (E.tab.relationRows n))
    (h : c.check = true) :
    Nonempty (BCModel n E ≃+ (Fin (freeRank (diagEntry (Sparse.SparseMat.toMat m k c.D))) → ℤ) ×
      Π i : Fin (torsionInvariants (diagEntry (Sparse.SparseMat.toMat m k c.D))).length,
        ZMod ((torsionInvariants (diagEntry (Sparse.SparseMat.toMat m k c.D))).get i)) := by
  refine bc_of_check E n hm hk c.toCertificate ?_ (Sparse.SparseCertificate.check_toCertificate h)
  show Sparse.SparseMat.toMat m k c.A = _
  rw [← Sparse.toMat_toDense, hA]

/-- `bc_of_sparse_check` with explicit values `f`, `L`. -/
theorem bc_of_sparse_check_inv {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ) {m k : ℕ}
    (hm : (E.tab.relationRows n).length = m) (hk : (E.tab.symbols n).length = k)
    (c : Sparse.SparseCertificate m k)
    (hA : Sparse.SparseMat.toDense m k c.A = denseRows k (E.tab.relationRows n))
    (h : c.check = true) (f : ℕ) (L : List ℕ)
    (hf : freeRank (diagEntry (Sparse.SparseMat.toMat m k c.D)) = f)
    (hL : torsionInvariants (diagEntry (Sparse.SparseMat.toMat m k c.D)) = L) :
    Nonempty (BCModel n E ≃+ (Fin f → ℤ) × Π i : Fin L.length, ZMod (L.get i)) := by
  subst hf hL
  exact bc_of_sparse_check E n hm hk c hA h

/-! ## The same, with the data as `List (List ℤ)` literals and the four conjuncts separate -/

/-- **`bc_of_check` from generated data** (`SNFCert/Data/*.lean`: `A U V D Uinv Vinv : List (List Int)`).
The four conjuncts of `Certificate.check` are separate hypotheses so that each can be a separate
`decide +kernel` (measured in the project: ≈ 5× faster than one `decide` for `check = true`). -/
theorem bc_of_data {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ) {m k : ℕ}
    (hm : (E.tab.relationRows n).length = m) (hk : (E.tab.symbols n).length = k)
    (A U V D Ui Vi : List (List ℤ))
    (hA : denseRows k (E.tab.relationRows n) = A)
    (hUAV : toMat m m U * toMat m k A * toMat k k V = toMat m k D)
    (hUUi : toMat m m U * toMat m m Ui = 1) (hVVi : toMat k k V * toMat k k Vi = 1)
    (hD : IsDiagRect (toMat m k D)) :
    Nonempty (BCModel n E ≃+ (Fin (freeRank (diagEntry (toMat m k D))) → ℤ) ×
      Π i : Fin (torsionInvariants (diagEntry (toMat m k D))).length,
        ZMod ((torsionInvariants (diagEntry (toMat m k D))).get i)) := by
  let c : Certificate m k :=
    { A := toMat m k A, U := toMat m m U, V := toMat k k V, D := toMat m k D,
      Uinv := toMat m m Ui, Vinv := toMat k k Vi }
  have hc : c.check = true := by
    simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hUAV, hUUi⟩, hVVi⟩, hD⟩
  exact bc_of_check E n hm hk c (by show toMat m k A = _; rw [hA]) hc

/-- `bc_of_data` with explicit values `f`, `L`. -/
theorem bc_of_data_inv {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ) {m k : ℕ}
    (hm : (E.tab.relationRows n).length = m) (hk : (E.tab.symbols n).length = k)
    (A U V D Ui Vi : List (List ℤ))
    (hA : denseRows k (E.tab.relationRows n) = A)
    (hUAV : toMat m m U * toMat m k A * toMat k k V = toMat m k D)
    (hUUi : toMat m m U * toMat m m Ui = 1) (hVVi : toMat k k V * toMat k k Vi = 1)
    (hD : IsDiagRect (toMat m k D)) (f : ℕ) (L : List ℕ)
    (hf : freeRank (diagEntry (toMat m k D)) = f) (hL : torsionInvariants (diagEntry (toMat m k D)) = L) :
    Nonempty (BCModel n E ≃+ (Fin f → ℤ) × Π i : Fin L.length, ZMod (L.get i)) := by
  subst hf hL
  exact bc_of_data E n hm hk A U V D Ui Vi hA hUAV hUUi hVVi hD

/-! ## Reading the answer: two frequent shapes -/

/-- `ℤ^0 × ℤ/d ≃ ℤ/d` (a single cyclic torsion factor). -/
def equivZModSingle (d : ℕ) :
    ((Fin 0 → ℤ) × Π i : Fin [d].length, ZMod ([d].get i)) ≃+ ZMod d :=
  letI : Unique (Fin [d].length) := inferInstanceAs (Unique (Fin 1))
  AddEquiv.uniqueProd.trans (AddEquiv.piUnique (fun i : Fin [d].length => ZMod ([d].get i)))

/-- `ℤ^1 × (no torsion) ≃ ℤ`. -/
def equivIntRankOne :
    ((Fin 1 → ℤ) × Π i : Fin ([] : List ℕ).length, ZMod (([] : List ℕ).get i)) ≃+ ℤ :=
  letI : IsEmpty (Fin ([] : List ℕ).length) := inferInstanceAs (IsEmpty (Fin 0))
  AddEquiv.prodUnique.trans (AddEquiv.funUnique (Fin 1) ℤ)

/-- Result with free rank `0` and torsion list `[d]`: `BC_n(G) ≃ ℤ/d`. -/
theorem bc_zmod_of_data {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ) {m k : ℕ}
    (hm : (E.tab.relationRows n).length = m) (hk : (E.tab.symbols n).length = k)
    (A U V D Ui Vi : List (List ℤ))
    (hA : denseRows k (E.tab.relationRows n) = A)
    (hUAV : toMat m m U * toMat m k A * toMat k k V = toMat m k D)
    (hUUi : toMat m m U * toMat m m Ui = 1) (hVVi : toMat k k V * toMat k k Vi = 1)
    (hD : IsDiagRect (toMat m k D)) (d : ℕ)
    (hinv : freeRank (diagEntry (toMat m k D)) = 0 ∧
      torsionInvariants (diagEntry (toMat m k D)) = [d]) :
    Nonempty (BCModel n E ≃+ ZMod d) := by
  obtain ⟨e⟩ := bc_of_data_inv E n hm hk A U V D Ui Vi hA hUAV hUUi hVVi hD 0 [d] hinv.1 hinv.2
  exact ⟨e.trans (equivZModSingle d)⟩

/-- Result with free rank `1` and no torsion: `BC_n(G) ≃ ℤ`. -/
theorem bc_int_of_data {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (n : ℕ) {m k : ℕ}
    (hm : (E.tab.relationRows n).length = m) (hk : (E.tab.symbols n).length = k)
    (A U V D Ui Vi : List (List ℤ))
    (hA : denseRows k (E.tab.relationRows n) = A)
    (hUAV : toMat m m U * toMat m k A * toMat k k V = toMat m k D)
    (hUUi : toMat m m U * toMat m m Ui = 1) (hVVi : toMat k k V * toMat k k Vi = 1)
    (hD : IsDiagRect (toMat m k D))
    (hinv : freeRank (diagEntry (toMat m k D)) = 1 ∧
      torsionInvariants (diagEntry (toMat m k D)) = []) :
    Nonempty (BCModel n E ≃+ ℤ) := by
  obtain ⟨e⟩ := bc_of_data_inv E n hm hk A U V D Ui Vi hA hUAV hUUi hVVi hD 1 [] hinv.1 hinv.2
  exact ⟨e.trans equivIntRankOne⟩

/-! ## Groups given by a Cayley table (end to end) -/

section Table

open FinGroupTable

variable (T : FinGroupTable) (hT : T.IsGroupTab)

/-- **REVIEW (table → `BCModel` → group).**  `bc_of_data` for the Mathlib group `Carrier T hT` of a Cayley table
(`GroupTab.lean`).  The hypotheses are stated for `T.toGTab` — the table *as the user wrote it* — because
`enum_tab` proves that the model computes exactly that table from `enum T hT`. -/
theorem bc_of_table_data (n : ℕ) {m k : ℕ}
    (hm : (T.toGTab.relationRows n).length = m) (hk : (T.toGTab.symbols n).length = k)
    (A U V D Ui Vi : List (List ℤ))
    (hA : denseRows k (T.toGTab.relationRows n) = A)
    (hUAV : toMat m m U * toMat m k A * toMat k k V = toMat m k D)
    (hUUi : toMat m m U * toMat m m Ui = 1) (hVVi : toMat k k V * toMat k k Vi = 1)
    (hD : IsDiagRect (toMat m k D)) :
    Nonempty (BCModel n (enum T hT) ≃+ (Fin (freeRank (diagEntry (toMat m k D))) → ℤ) ×
      Π i : Fin (torsionInvariants (diagEntry (toMat m k D))).length,
        ZMod ((torsionInvariants (diagEntry (toMat m k D))).get i)) := by
  rw [← enum_tab T hT] at hm hk hA
  exact bc_of_data (enum T hT) n hm hk A U V D Ui Vi hA hUAV hUUi hVVi hD

/-- `bc_zmod_of_data` for a table group. -/
theorem bc_zmod_of_table_data (n : ℕ) {m k : ℕ}
    (hm : (T.toGTab.relationRows n).length = m) (hk : (T.toGTab.symbols n).length = k)
    (A U V D Ui Vi : List (List ℤ))
    (hA : denseRows k (T.toGTab.relationRows n) = A)
    (hUAV : toMat m m U * toMat m k A * toMat k k V = toMat m k D)
    (hUUi : toMat m m U * toMat m m Ui = 1) (hVVi : toMat k k V * toMat k k Vi = 1)
    (hD : IsDiagRect (toMat m k D)) (d : ℕ)
    (hinv : freeRank (diagEntry (toMat m k D)) = 0 ∧
      torsionInvariants (diagEntry (toMat m k D)) = [d]) :
    Nonempty (BCModel n (enum T hT) ≃+ ZMod d) := by
  rw [← enum_tab T hT] at hm hk hA
  exact bc_zmod_of_data (enum T hT) n hm hk A U V D Ui Vi hA hUAV hUUi hVVi hD d hinv

/-- `bc_int_of_data` for a table group. -/
theorem bc_int_of_table_data (n : ℕ) {m k : ℕ}
    (hm : (T.toGTab.relationRows n).length = m) (hk : (T.toGTab.symbols n).length = k)
    (A U V D Ui Vi : List (List ℤ))
    (hA : denseRows k (T.toGTab.relationRows n) = A)
    (hUAV : toMat m m U * toMat m k A * toMat k k V = toMat m k D)
    (hUUi : toMat m m U * toMat m m Ui = 1) (hVVi : toMat k k V * toMat k k Vi = 1)
    (hD : IsDiagRect (toMat m k D))
    (hinv : freeRank (diagEntry (toMat m k D)) = 1 ∧
      torsionInvariants (diagEntry (toMat m k D)) = []) :
    Nonempty (BCModel n (enum T hT) ≃+ ℤ) := by
  rw [← enum_tab T hT] at hm hk hA
  exact bc_int_of_data (enum T hT) n hm hk A U V D Ui Vi hA hUAV hUUi hVVi hD hinv

end Table

end SNFCert.Lib
