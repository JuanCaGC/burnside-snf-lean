import SNFCert.Cert.Lemmas

/-!
# Statements that `#snf_cert … target <term>` and `#snf_cert … strict` instantiate (Task L6)

`#snf_cert "file" … as name` proves a statement about **the matrix read from the file**.  If a producer replaces the
whole certificate by a coherent certificate of another matrix, the statement silently becomes a statement about that
other matrix (`docs/reports/GPT_audit_library.md` §1).  The lemmas below close this gap in the same way as
`bc_table_sparse` does for `BCModel` (task F4): the *matrix of interest* `M` (resp. a dense list `Td`) is an argument
supplied by the **user**, the certificate's `A` is only a witness, and the kernel has to prove `toMat A = M`
(resp. `toMat A = toMat Td`) before the theorem is accepted.  The conclusion is stated about `M` (resp. `toMat m n Td`),
never about the literal `A` of the file.

* `sparse_group_target`, `dense_group_target` : target `M : Matrix (Fin m) (Fin n) ℤ`.
* `sparse_group_list`, `dense_group_list`     : target a dense `Td : List (List ℤ)` with `WF m n Td` (exactly `m` rows of
  length `n`: the dimensions in the statement are the shape of the user's list, not padding).
* `SmithDiag`, `strictify`                    : the optional *strict* mode: the diagonal is a Smith diagonal
  (`d₀ ∣ d₁ ∣ …`, all `≥ 0`, hence zeros last), and then `torsionInvariants` is a divisibility chain.
  Uniqueness of the invariant factors is not proved here.

Only the existing, unchanged theorems `sparse_group`, `dense_group` (themselves instances of `SparseCertificate.sound`,
`Certificate.sound`) are used.
-/

open Matrix

namespace SNFCert
namespace Cert

open Sparse

/-! ## Strict mode: Smith divisibility chain -/

/-- REVIEW: `d` is a *Smith diagonal*: `d₀ ∣ d₁ ∣ ⋯ ∣ d_{n-1}` (`IsChain`, `Checker.lean`; since `0 ∣ x ↔ x = 0` this forces
the zeros to come last) and every `dⱼ ≥ 0` (so `D` is literally in Smith normal form, not just up to signs).  The kernel
decides it by `decide +kernel`. -/
def SmithDiag {n : ℕ} (d : Fin n → ℤ) : Prop := IsChain d ∧ ∀ j, 0 ≤ d j

instance {n : ℕ} (d : Fin n → ℤ) : Decidable (SmithDiag d) := by unfold SmithDiag; infer_instance

theorem isChain_dvd_of_le {n : ℕ} {d : Fin n → ℤ} (h : IsChain d) {j k : Fin n} (hjk : j ≤ k) : d j ∣ d k := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨k, hk⟩ := k
  have hjk' : j ≤ k := hjk
  clear hjk
  induction k, hjk' using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k hjk ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    exact (ih hk').trans (h ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl)

/-- The torsion invariants of a chain-diagonal form a divisibility chain. -/
theorem torsionInvariants_isChain {n : ℕ} (d : Fin n → ℤ) (h : IsChain d) :
    List.IsChain (· ∣ ·) (torsionInvariants d) := by
  unfold torsionInvariants
  apply List.Pairwise.isChain
  rw [List.pairwise_map]
  apply List.Pairwise.filter
  exact (List.pairwise_lt_finRange n).imp fun hlt => Int.natAbs_dvd_natAbs.mpr (isChain_dvd_of_le h hlt.le)

/-- REVIEW (strict mode).  If the diagonal `d` of the certificate is a Smith diagonal and `T = torsionInvariants d`, the
statement `P` that was proved (the isomorphism with `ℤ^f × Π ℤ/Tᵢ`) can be strengthened by `T₀ ∣ T₁ ∣ ⋯`: the list is then
in Smith invariant-factor form.  This theorem adds only the divisibility-chain assertion; uniqueness of the
invariant factors is not proved here. -/
theorem strictify {P : Prop} {n : ℕ} {d : Fin n → ℤ} {T : List ℕ} (hT : torsionInvariants d = T)
    (hS : SmithDiag d) (hP : P) : P ∧ List.IsChain (· ∣ ·) T :=
  ⟨hP, hT ▸ torsionInvariants_isChain d hS.1⟩

/-! ## Target matrix -/

/-- REVIEW (`#snf_cert … target M`, sparse design).  `M : Matrix (Fin m) (Fin n) ℤ` is supplied by the user.  If the
sparse matrix `A` (the one of the certificate file) has the same entries as `M` (`hM : SparseMat.toMat m n A = M`, decided
entry by entry by the kernel) and the sparse certificate passes its five checks, then `Coker M ≃+ ℤ^f × Π ℤ/Tᵢ`.  The
conclusion is about `M`; `A` occurs only in hypotheses. -/
theorem sparse_group_target (m n f : ℕ) (T : List ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (A U V Ui Vi Tm : SparseMat)
    (d : List ℤ)
    (hM : SparseMat.toMat m n A = M)
    (h1 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkShape = true)
    (h2 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkUA = true)
    (h3 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkTV = true)
    (h4 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkUUinv = true)
    (h5 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkVVinv = true)
    (hf : freeRank (diagEntry (SparseMat.toMat m n (diagS m d))) = f)
    (hT : torsionInvariants (diagEntry (SparseMat.toMat m n (diagS m d))) = T) :
    Nonempty (Coker M ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) := by
  subst hM
  exact sparse_group m n f T A U V Ui Vi Tm d h1 h2 h3 h4 h5 hf hT

/-- REVIEW (`#snf_cert … dense target M`).  As `sparse_group_target` for the dense checker; additionally the file's `A`
must have exactly `m` rows of length `n` (`hWA`), so a certificate of another shape is rejected by the kernel even if
`toMat`'s padding/truncation would make the entries agree. -/
theorem dense_group_target (m n f : ℕ) (T : List ℕ) (M : Matrix (Fin m) (Fin n) ℤ) (A U V D Ui Vi : List (List ℤ))
    (_hWA : WF m n A = true)
    (hM : toMat m n A = M)
    (h1 : toMat m m U * toMat m n A * toMat n n V = toMat m n D)
    (h2 : toMat m m U * toMat m m Ui = 1)
    (h3 : toMat n n V * toMat n n Vi = 1)
    (h4 : IsDiagRect (toMat m n D))
    (hf : freeRank (diagEntry (toMat m n D)) = f)
    (hT : torsionInvariants (diagEntry (toMat m n D)) = T) :
    Nonempty (Coker M ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) := by
  subst hM
  exact dense_group m n f T A U V D Ui Vi h1 h2 h3 h4 hf hT

/-- REVIEW (`#snf_cert … target L`, `L : List (List ℤ)`, sparse design).  The target is the dense list `Td`, which must have
exactly `m` rows of length `n` (`hW`); the statement is about `toMat m n Td`, and the kernel proves that this equals the
matrix `A` of the file entry by entry. -/
theorem sparse_group_list (m n f : ℕ) (T : List ℕ) (Td : List (List ℤ)) (A U V Ui Vi Tm : SparseMat) (d : List ℤ)
    (_hW : WF m n Td = true)
    (hM : SparseMat.toMat m n A = toMat m n Td)
    (h1 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkShape = true)
    (h2 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkUA = true)
    (h3 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkTV = true)
    (h4 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkUUinv = true)
    (h5 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkVVinv = true)
    (hf : freeRank (diagEntry (SparseMat.toMat m n (diagS m d))) = f)
    (hT : torsionInvariants (diagEntry (SparseMat.toMat m n (diagS m d))) = T) :
    Nonempty (Coker (toMat m n Td) ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) :=
  sparse_group_target m n f T (toMat m n Td) A U V Ui Vi Tm d hM h1 h2 h3 h4 h5 hf hT

/-- REVIEW (`#snf_cert … dense target L`, `L : List (List ℤ)`).  Dense checker, dense-list target; `hW`, `hWA` say that the
target and the file's `A` both have exactly `m` rows of length `n`. -/
theorem dense_group_list (m n f : ℕ) (T : List ℕ) (Td : List (List ℤ)) (A U V D Ui Vi : List (List ℤ))
    (_hW : WF m n Td = true)
    (hWA : WF m n A = true)
    (hM : toMat m n A = toMat m n Td)
    (h1 : toMat m m U * toMat m n A * toMat n n V = toMat m n D)
    (h2 : toMat m m U * toMat m m Ui = 1)
    (h3 : toMat n n V * toMat n n Vi = 1)
    (h4 : IsDiagRect (toMat m n D))
    (hf : freeRank (diagEntry (toMat m n D)) = f)
    (hT : torsionInvariants (diagEntry (toMat m n D)) = T) :
    Nonempty (Coker (toMat m n Td) ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) :=
  dense_group_target m n f T (toMat m n Td) A U V D Ui Vi hWA hM h1 h2 h3 h4 hf hT

end Cert
end SNFCert
