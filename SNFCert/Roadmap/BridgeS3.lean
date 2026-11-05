import Mathlib
import SNFCert.Roadmap.Thm52Conj
import SNFCert.Roadmap.Thm52S3
import SNFCert.BC.BC2S3

/-!
# B2 — the S₃ bridge: abstract `BC₂(S₃)` (paper definition, R7) versus the executable model `BCModel 2 s3E`

Part 1 (this part): the dictionary.  The 11 columns of `BCModel 2 s3E` are read as *abstract* symbols
`φ j : Sym (Perm (Fin 3)) 2`:

* `H` is the subgroup whose elements are the indices listed in the model's `H` list (`Hk`);
* `Y = H` (for S₃, `H ≤ Y ≤ Z(H)` forces `Y = H`, proved in part 2);
* `β` is the multiset of Circle-valued characters `x ↦ ζ ^ (model value list at x)`, `ζ = exp(2πi/6)`
  (the model's characters are `H → ℤ/D`, `D = 6`, value `k` = `ζ_D^k`), extended by `1` off `H` (R7's convention).
Every finite check is a `decide +kernel` statement about natural-number tables.
-/

open SNFCert Matrix
open SNFCert.Roadmap.Thm52

namespace SNFCert.Roadmap.BridgeS3

abbrev S3 := Equiv.Perm (Fin 3)

/-- Index of a group element in the model's enumeration `s3els` of `Perm (Fin 3)`. -/
def idx (g : S3) : ℕ := BC.s3els.idxOf g

/-- **REVIEW:** the four abelian subgroups `≠ 1` of `S₃`, written as the *index lists* the model uses for `H`
(`direct_symbols_S3_n2.txt`): `⟨(2 3)⟩ = [0,1]`, `⟨(1 2)⟩ = [0,2]`, `A₃ = [0,3,4]`, `⟨(1 3)⟩ = [0,5]`. -/
def Hidx : Fin 4 → List ℕ := ![[0, 1], [0, 2], [0, 3, 4], [0, 5]]

/-- The subgroup of `S₃` whose elements are those with index in `Hidx h`. -/
def Hk (h : Fin 4) : Subgroup S3 where
  carrier := {g | idx g ∈ Hidx h}
  mul_mem' := by
    have key : ∀ h : Fin 4, ∀ a b : S3, idx a ∈ Hidx h → idx b ∈ Hidx h → idx (a * b) ∈ Hidx h := by
      decide +kernel
    exact fun {a b} ha hb => key h a b ha hb
  one_mem' := by
    have key : ∀ h : Fin 4, idx 1 ∈ Hidx h := by decide +kernel
    exact key h
  inv_mem' := by
    have key : ∀ h : Fin 4, ∀ a : S3, idx a ∈ Hidx h → idx a⁻¹ ∈ Hidx h := by decide +kernel
    exact fun {a} ha => key h a ha

theorem mem_Hk {h : Fin 4} {g : S3} : g ∈ Hk h ↔ idx g ∈ Hidx h := Iff.rfl

theorem Hk_comm : ∀ (h : Fin 4) (x y : S3), x ∈ Hk h → y ∈ Hk h → x * y = y * x := by
  have : ∀ (h : Fin 4) (x y : S3), idx x ∈ Hidx h → idx y ∈ Hidx h → x * y = y * x := by decide +kernel
  exact fun h x y hx hy => this h x y hx hy

theorem Hk_inj : ∀ h h' : Fin 4, Hk h = Hk h' → h = h' := by
  have : ∀ h h' : Fin 4, (∀ x : S3, idx x ∈ Hidx h ↔ idx x ∈ Hidx h') → h = h' := by decide +kernel
  exact fun h h' e => this h h' fun x => by simpa [mem_Hk] using SetLike.ext_iff.1 e x

/-- `Z_S₃(H) ≤ H`. -/
theorem cent_le (h : Fin 4) : ∀ y : S3, (∀ x ∈ Hk h, x * y = y * x) → y ∈ Hk h := by
  have : ∀ y : S3, (∀ x : S3, idx x ∈ Hidx h → x * y = y * x) → idx y ∈ Hidx h := by
    revert h; decide +kernel
  exact fun y hy => this y hy

/-! ## `ζ = exp(2πi/6)` and the characters of the model -/

/-- The primitive 6th root of unity `ζ_6` in `Circle`. -/
noncomputable def ζ : Circle := Circle.exp (2 * Real.pi / 6)

theorem ζ_prim : IsPrimitiveRoot (ζ : ℂ) 6 := by
  have := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  convert this using 1
  rw [ζ, Circle.coe_exp]
  push_cast
  congr 1
  ring

theorem orderOf_ζ : orderOf ζ = 6 := by
  have h1 := ζ_prim.eq_orderOf
  have h2 := orderOf_injective Circle.coeHom Circle.coe_injective ζ
  rw [← h2]
  exact h1.symm

theorem ζ_pow_eq_iff (a b : ℕ) : ζ ^ a = ζ ^ b ↔ a % 6 = b % 6 := by
  rw [pow_eq_pow_iff_modEq, orderOf_ζ]; rfl

theorem ζ_pow_eq_one_iff (a : ℕ) : ζ ^ a = 1 ↔ a % 6 = 0 := by
  have := ζ_pow_eq_iff a 0
  rw [pow_zero] at this
  simpa using this

/-- Circle-valued function with prescribed exponent table. -/
noncomputable def lift (v : S3 → ℕ) : S3 → Circle := fun x => ζ ^ v x

theorem lift_mul (v w : S3 → ℕ) : lift v * lift w = lift (fun x => v x + w x) := by
  funext x; simp [lift, pow_add]

theorem lift_inv (v : S3 → ℕ) : (lift v)⁻¹ = lift (fun x => 5 * v x) := by
  funext x
  simp only [lift, Pi.inv_apply]
  rw [inv_eq_iff_mul_eq_one, ← pow_add, ζ_pow_eq_one_iff]
  omega

theorem lift_eq_iff (v w : S3 → ℕ) : lift v = lift w ↔ ∀ x, v x % 6 = w x % 6 := by
  constructor
  · intro h x; exact (ζ_pow_eq_iff _ _).1 (congrFun h x)
  · intro h; funext x; exact (ζ_pow_eq_iff _ _).2 (h x)

theorem lift_zero : lift (fun _ => 0) = 1 := by funext x; simp [lift]

/-- **REVIEW:** the five characters of the model that occur in `BC₂(S₃)`: `chrTab c` is the model's value list
(`Chr`, values mod 6 on the elements of `H` in the order of `Hidx`); `cH c` the subgroup it is a character of.
Order: `⟨(2 3)⟩`, `⟨(1 2)⟩`, `A₃` (two characters), `⟨(1 3)⟩`. -/
def chrTab : Fin 5 → List ℕ := ![[0, 3], [0, 3], [0, 2, 4], [0, 4, 2], [0, 3]]

def cH : Fin 5 → Fin 4 := ![0, 1, 2, 2, 3]

/-- **REVIEW:** exponent of `ζ` at the group element `x` for the model character `c`: the model's value
`Chr.val H χ x` for `x ∈ H`, and `0` (value `1`) off `H` (R7 extends characters by `1`). -/
def val (c : Fin 5) (x : S3) : ℕ :=
  if idx x ∈ Hidx (cH c) then BC.Chr.val (Hidx (cH c)) (chrTab c) (idx x) else 0

/-- The abstract (Circle-valued, extended by `1`) character of the model character `c`. -/
noncomputable def ch (c : Fin 5) : S3 → Circle := lift (val c)

theorem ch_apply (c : Fin 5) (x : S3) : ch c x = ζ ^ val c x := rfl

theorem val_off (c : Fin 5) (x : S3) (h : x ∉ Hk (cH c)) : val c x = 0 := by
  simp [val, mem_Hk.symm, h]

theorem val_hom : ∀ (c : Fin 5) (x y : S3), x ∈ Hk (cH c) → y ∈ Hk (cH c) →
    val c (x * y) % 6 = (val c x + val c y) % 6 := by
  have : ∀ (c : Fin 5) (x y : S3), idx x ∈ Hidx (cH c) → idx y ∈ Hidx (cH c) →
      val c (x * y) % 6 = (val c x + val c y) % 6 := by decide +kernel
  exact fun c x y hx hy => this c x y hx hy

theorem isChr_ch (c : Fin 5) : IsChr (Hk (cH c)) (ch c) := by
  refine ⟨fun g hg => ?_, fun x hx y hy => ?_⟩
  · rw [ch_apply, val_off c g hg]; rfl
  · rw [ch_apply, ch_apply, ch_apply, ← pow_add, ζ_pow_eq_iff]
    exact val_hom c x y hx hy

theorem ch_ne_one : ∀ c, ch c ≠ 1 := by
  have : ∀ c : Fin 5, ∃ x : S3, val c x % 6 ≠ 0 := by decide +kernel
  intro c h
  obtain ⟨x, hx⟩ := this c
  apply hx
  have := congrFun h x
  rw [ch_apply, Pi.one_apply, ζ_pow_eq_one_iff] at this
  exact this

theorem ch_gen : ∀ (c : Fin 5) (x : S3), x ∈ Hk (cH c) → ch c x = 1 → x = 1 := by
  have : ∀ (c : Fin 5) (x : S3), idx x ∈ Hidx (cH c) → val c x % 6 = 0 → x = 1 := by decide +kernel
  intro c x hx h
  rw [ch_apply, ζ_pow_eq_one_iff] at h
  exact this c x hx h

theorem ch_inj : Function.Injective ch := by
  have : ∀ c c' : Fin 5, (∀ x : S3, val c x % 6 = val c' x % 6) → c = c' := by decide +kernel
  exact fun c c' h => this c c' ((lift_eq_iff _ _).1 h)

end SNFCert.Roadmap.BridgeS3
