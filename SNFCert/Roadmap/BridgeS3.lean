import Mathlib
import SNFCert.Roadmap.Thm52Conj
import SNFCert.Roadmap.Thm52S3
import SNFCert.BC.BC2S3
import SNFCert.Roadmap.Pontryagin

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

/-- Abstract symbols of `SC₂(S₃)` (R7). -/
abbrev ASym := SNFCert.Roadmap.Thm52.Sym S3 2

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


/-! ## The 11 symbols -/

/-- **REVIEW:** the multisets `β` of the 11 columns of `BCModel 2 s3E` (order of `(s3E.tab.symbols 2)`), as
lists of the 5 characters above. -/
def mmL : Fin 11 → List (Fin 5) :=
  ![[0], [0, 0], [1], [1, 1], [2], [3], [2, 2], [2, 3], [3, 3], [4], [4, 4]]

def mm (j : Fin 11) : Multiset (Fin 5) := (mmL j : Multiset (Fin 5))

/-- The subgroup `H` of column `j` (index into `Hidx`). -/
def hh : Fin 11 → Fin 4 := ![0, 0, 1, 1, 2, 2, 2, 2, 2, 3, 3]

theorem mm_hh : ∀ j : Fin 11, ∀ c ∈ mmL j, cH c = hh j := by decide +kernel
theorem mmL_card : ∀ j : Fin 11, 1 ≤ (mmL j).length ∧ (mmL j).length ≤ 2 := by decide +kernel
theorem mm_inj : ∀ j j' : Fin 11, mm j = mm j' → j = j' := by decide +kernel

theorem mm_hh' (j : Fin 11) (c : Fin 5) (hc : c ∈ mm j) : cH c = hh j := mm_hh j c hc

theorem card_mm (j : Fin 11) : 1 ≤ Multiset.card (mm j) ∧ Multiset.card (mm j) ≤ 2 := mmL_card j

/-- **REVIEW:** the abstract symbol `(H, Y, β)` of column `j`: `H = Hk (hh j)`, `Y = H` and `β = ch` of the
model's characters.  (For `S₃` the side condition `H ≤ Y ≤ Z(H)` forces `Y = H`, see `sym_eq_phi`.) -/
noncomputable def φ (j : Fin 11) : ASym where
  H := Hk (hh j)
  Y := Hk (hh j)
  hHY := le_rfl
  hY := fun y hy => Subgroup.mem_centralizer_iff.2 fun x hx => Hk_comm _ x y hx hy
  β := (mm j).map ch
  isChr := fun b hb => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
    rw [← mm_hh' j c hc]; exact isChr_ch c
  ne_one := fun b hb => by
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.1 hb
    exact ch_ne_one c
  card_pos := by rw [Multiset.card_map]; exact (card_mm j).1
  card_le := by rw [Multiset.card_map]; exact (card_mm j).2
  gen := fun x hx h => by
    obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.lt_of_succ_le (card_mm j).1)
    refine ch_gen c x ?_ (h _ (Multiset.mem_map_of_mem _ hc))
    rw [mm_hh' j c hc]; exact hx

theorem φ_β (j : Fin 11) : (φ j).β = (mm j).map ch := rfl
theorem φ_H (j : Fin 11) : (φ j).H = Hk (hh j) := rfl

theorem φ_inj : Function.Injective φ := by
  intro j j' h
  have h1 := congrArg Thm52.Sym.β h
  exact mm_inj j j' (Multiset.map_injective ch_inj h1)

/-! ### Completeness: every abstract symbol of `S₃` (for `n = 2`) is some `φ j` -/

theorem Hk_pow_mem {h : Fin 4} {x : S3} (hx : x ∈ Hk h) (n : ℕ) : x ^ n ∈ Hk h := Subgroup.pow_mem _ hx n

/-- Every subgroup `H ≠ 1` of `S₃` with `H ≤ Z(H)` is one of the four `Hk h`. -/
theorem H_cases (H : Subgroup S3) (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (hne : H ≠ ⊥) :
    ∃ h, H = Hk h := by
  obtain ⟨⟨x, hx⟩, hx1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.1 hne)
  have key : ∀ x : S3, x ≠ 1 → ∃ h : Fin 4, idx x ∈ Hidx h ∧ (∀ y : S3, x * y = y * x → idx y ∈ Hidx h) ∧
      ∀ y : S3, idx y ∈ Hidx h → ∃ n : Fin 3, y = x ^ (n : ℕ) := by decide +kernel
  obtain ⟨h, h1, h2, h3⟩ := key x (fun e => hx1 (Subtype.ext e))
  refine ⟨h, le_antisymm (fun y hy => h2 y (hcomm x hx y hy) ) ?_⟩
  intro y hy
  obtain ⟨n, rfl⟩ := h3 y hy
  exact H.pow_mem hx n


/-! #### Characters of the four subgroups are exactly the model's characters -/

/-- A generator of `Hk h` and its order (`C₂` or `C₃`). -/
def gh : Fin 4 → S3 := ![Equiv.swap 1 2, Equiv.swap 0 1, finRotate 3, Equiv.swap 0 2]
def ordh : Fin 4 → ℕ := ![2, 2, 3, 2]

theorem gh_mem : ∀ h : Fin 4, gh h ∈ Hk h := by
  have : ∀ h : Fin 4, idx (gh h) ∈ Hidx h := by decide +kernel
  exact this

theorem gh_pow_ord : ∀ h : Fin 4, gh h ^ ordh h = 1 := by decide +kernel

theorem ordh_dvd : ∀ h : Fin 4, ordh h ∣ 6 := by decide

theorem Hk_pow : ∀ (h : Fin 4) (x : S3), x ∈ Hk h → ∃ n : Fin 3, n.val < ordh h ∧ x = gh h ^ n.val := by
  have : ∀ (h : Fin 4) (x : S3), idx x ∈ Hidx h → ∃ n : Fin 3, n.val < ordh h ∧ x = gh h ^ n.val := by
    decide +kernel
  exact this

theorem key_k : ∀ (h : Fin 4) (k : Fin 6), (k.val * ordh h) % 6 = 0 → k.val ≠ 0 →
    ∃ c, cH c = h ∧ ∀ n : Fin 3, n.val < ordh h → val c (gh h ^ n.val) % 6 = (k.val * n.val) % 6 := by
  decide +kernel

theorem _root_.SNFCert.Roadmap.Thm52.IsChr.pow_apply {H : Subgroup S3} {b : S3 → Circle} (hb : IsChr H b) {x : S3} (hx : x ∈ H) (n : ℕ) :
    b (x ^ n) = b x ^ n := by
  induction n with
  | zero => simp [hb.map_one']
  | succ n ih => rw [pow_succ, hb.2 _ (H.pow_mem hx n) _ hx, ih, pow_succ]

/-- Every nontrivial character of `Hk h` (R7's sense) is one of the model's characters. -/
theorem chr_cases (h : Fin 4) (b : S3 → Circle) (hb : IsChr (Hk h) b) (hne : b ≠ 1) :
    ∃ c, cH c = h ∧ b = ch c := by
  have hg : gh h ∈ Hk h := gh_mem h
  have hz : b (gh h) ^ ordh h = 1 := by rw [← hb.pow_apply hg, gh_pow_ord, hb.map_one']
  have hz6 : b (gh h) ^ 6 = 1 := by
    obtain ⟨m, hm⟩ := ordh_dvd h
    rw [hm, pow_mul, hz, one_pow]
  obtain ⟨k, hk6, hk⟩ : ∃ k < 6, ζ ^ k = b (gh h) := by
    obtain ⟨i, hi, hi'⟩ := ζ_prim.eq_pow_of_pow_eq_one (ξ := ((b (gh h) : Circle) : ℂ))
      (by simpa using congrArg (fun w : Circle => (w : ℂ)) hz6)
    exact ⟨i, hi, Circle.coe_injective (by simpa using hi')⟩
  have hkord : (k * ordh h) % 6 = 0 := by
    rw [← ζ_pow_eq_one_iff, pow_mul, hk, hz]
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hne
    funext x
    by_cases hx : x ∈ Hk h
    · obtain ⟨n, -, rfl⟩ := Hk_pow h x hx
      rw [hb.pow_apply hg, ← hk]; simp
    · exact hb.1 x hx
  obtain ⟨c, hc, hv⟩ := key_k h ⟨k, hk6⟩ hkord hk0
  refine ⟨c, hc, funext fun x => ?_⟩
  by_cases hx : x ∈ Hk h
  · obtain ⟨n, hn, rfl⟩ := Hk_pow h x hx
    rw [hb.pow_apply hg, ← hk, ch_apply, ← pow_mul, ζ_pow_eq_iff]
    exact (hv n hn).symm
  · rw [hb.1 x hx, ch_apply, val_off c x (by rwa [hc]), pow_zero]

theorem exists_map_of_forall (h : Fin 4) (β : Multiset (S3 → Circle))
    (hβ : ∀ b ∈ β, ∃ c, cH c = h ∧ b = ch c) : ∃ m : Multiset (Fin 5), β = m.map ch ∧ ∀ c ∈ m, cH c = h := by
  induction β using Multiset.induction_on with
  | empty => exact ⟨0, rfl, by simp⟩
  | cons b β ih =>
    obtain ⟨c, hc, rfl⟩ := hβ b (Multiset.mem_cons_self _ _)
    obtain ⟨m, hm, hmc⟩ := ih (fun b hb => hβ b (Multiset.mem_cons_of_mem hb))
    refine ⟨c ::ₘ m, by simp [hm], ?_⟩
    intro c' hc'
    rcases Multiset.mem_cons.1 hc' with rfl | h'
    · exact hc
    · exact hmc c' h'

theorem exists_col : (∀ a : Fin 5, ∃ j, mm j = {a} ∧ hh j = cH a) ∧
    (∀ a b : Fin 5, cH a = cH b → ∃ j, mm j = {a, b} ∧ hh j = cH a) := by
  decide +kernel

/-- **Completeness.**  Every abstract symbol of `S₃` at `n = 2` is the symbol of one of the 11 model columns. -/
theorem sym_eq_phi (s : ASym) : ∃ j, φ j = s := by
  have hcomm : ∀ x ∈ s.H, ∀ y ∈ s.H, x * y = y * x := fun x hx y hy =>
    Subgroup.mem_centralizer_iff.1 (s.hY (s.hHY hy)) x hx
  have hbot : s.H ≠ ⊥ := by
    intro hH
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 s.card_pos
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (s.ne_one b hb)
    by_cases hxH : x ∈ s.H
    · rw [hH, Subgroup.mem_bot] at hxH
      exact hx (by rw [hxH]; exact (s.isChr b hb).map_one')
    · exact hx ((s.isChr b hb).1 x hxH)
  obtain ⟨h, hH⟩ := H_cases s.H hcomm hbot
  have hY : s.Y = s.H := by
    refine le_antisymm (fun y hy => ?_) s.hHY
    rw [hH]
    refine cent_le h y fun x hx => ?_
    rw [← hH] at hx
    exact (Subgroup.mem_centralizer_iff.1 (s.hY hy) x hx)
  have hβ : ∀ b ∈ s.β, ∃ c, cH c = h ∧ b = ch c := fun b hb =>
    chr_cases h b (hH ▸ s.isChr b hb) (s.ne_one b hb)
  obtain ⟨m, hm, hmc⟩ := exists_map_of_forall h s.β hβ
  have hcard : Multiset.card m = 1 ∨ Multiset.card m = 2 := by
    have h1 := s.card_pos; have h2 := s.card_le
    rw [hm, Multiset.card_map] at h1 h2; omega
  obtain ⟨j, hj, hjh⟩ : ∃ j, mm j = m ∧ hh j = h := by
    rcases hcard with h1 | h2
    · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h1
      obtain ⟨j, hj, hjh⟩ := exists_col.1 a
      exact ⟨j, hj, hjh.trans (hmc a (Multiset.mem_singleton_self a))⟩
    · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h2
      have ha := hmc a (by simp)
      have hb := hmc b (by simp)
      obtain ⟨j, hj, hjh⟩ := exists_col.2 a b (ha.trans hb.symm)
      exact ⟨j, hj, hjh.trans ha⟩
  refine ⟨j, Thm52.Sym.ext ?_ ?_ ?_⟩
  · rw [φ_H, hjh, hH]
  · rw [show (φ j).Y = Hk (hh j) from rfl, hjh, hY, hH]
  · rw [φ_β, hj, hm]

theorem φ_surj : Function.Surjective φ := sym_eq_phi

/-- **The dictionary.**  Columns of the model `≃` abstract symbols of `S₃` at `n = 2`. -/
noncomputable def φeq : Fin 11 ≃ ASym := Equiv.ofBijective φ ⟨φ_inj, φ_surj⟩


/-! ## Free side: `FreeSym ≃ ℤ¹¹` and the combinatorial relation vectors -/

noncomputable def ψ : ASym → Fin 11 := φeq.symm

theorem φ_ψ (s : ASym) : φ (ψ s) = s := φeq.apply_symm_apply s
theorem ψ_φ (j : Fin 11) : ψ (φ j) = j := φeq.symm_apply_apply j

theorem β_eq (s : ASym) : s.β = (mm (ψ s)).map ch := by
  conv_lhs => rw [← φ_ψ s]
  rfl

/-- **REVIEW:** `SC₂(S₃) = ℤ^{ASym}` identified with `ℤ¹¹` (column `j` ↔ the symbol `φ j`). -/
noncomputable def fe : FreeSym S3 2 ≃ₗ[ℤ] (Fin 11 → ℤ) :=
  (Finsupp.domLCongr φeq.symm).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 11))

theorem fe_single (s : ASym) (a : ℤ) : fe (Finsupp.single s a) = Pi.single (ψ s) a := by
  simp [fe, ψ]

/-- Basis vector `e_j` of `ℤ¹¹`. -/
def e (j : Fin 11) : Fin 11 → ℤ := Pi.single j 1

/-- Column of a multiset of characters (inverse of `mm`, default `0`). -/
def ix (m : Multiset (Fin 5)) : Fin 11 := ((List.finRange 11).find? fun j => decide (mm j = m)).getD 0

theorem ix_mm : ∀ j, ix (mm j) = j := by decide +kernel

theorem ψ_eq_ix (s : ASym) : ψ s = ix (mm (ψ s)) := (ix_mm _).symm

/-! ### Computable character arithmetic -/

abbrev csubOK (c1 c2 c3 : Fin 5) : Prop := ∀ x : S3, (val c1 x + 5 * val c2 x) % 6 = val c3 x % 6

/-- `c1 - c2` among the model's characters (default `0` if it is not one). -/
def csub (c1 c2 : Fin 5) : Fin 5 := ((List.finRange 5).find? fun c3 => decide (csubOK c1 c2 c3)).getD 0

theorem csub_spec : ∀ c1 c2 c3 : Fin 5, csubOK c1 c2 c3 → csub c1 c2 = c3 := by decide +kernel

/-- Action of `g ∈ S₃` on the model's characters, `b^g (x) = b (g⁻¹ x g)`. -/
def cact (g : S3) (c : Fin 5) : Fin 5 :=
  ((List.finRange 5).find? fun c' => decide (∀ x : S3, val c (g⁻¹ * x * g) % 6 = val c' x % 6)).getD 0

theorem cact_spec : ∀ (g : S3) (c : Fin 5) (x : S3), val c (g⁻¹ * x * g) % 6 = val (cact g c) x % 6 := by
  decide +kernel

theorem cF_ch (g : S3) (c : Fin 5) : cF g (ch c) = ch (cact g c) := by
  funext x
  rw [cF_apply, ch_apply, ch_apply, ζ_pow_eq_iff]
  exact cact_spec g c x

theorem ch_mul_eq_one {c c' : Fin 5} : ch c * ch c' = 1 ↔ ∀ x : S3, (val c x + val c' x) % 6 = 0 := by
  rw [ch, ch, lift_mul, ← lift_zero, lift_eq_iff]

theorem ch_sub {c1 c2 c3 : Fin 5} : ch c3 = ch c1 * (ch c2)⁻¹ ↔ csubOK c1 c2 c3 := by
  rw [ch, ch, ch, lift_inv, lift_mul, lift_eq_iff]
  exact ⟨fun h x => (h x).symm, fun h x => (h x).symm⟩

theorem val_one : ∀ c : Fin 5, val c 1 = 0 := by decide +kernel

theorem same_H_one : ∀ c1 c2 : Fin 5, c1 ≠ c2 → cH c1 = cH c2 → ∀ x : S3, idx x ∈ Hidx (cH c1) →
    val c1 x % 6 = val c2 x % 6 → x = 1 := by decide +kernel

theorem cSub_Hk : ∀ (g : S3) (c : Fin 5) (x : S3),
    (idx (g⁻¹ * x * g) ∈ Hidx (cH c)) ↔ idx x ∈ Hidx (cH (cact g c)) := by decide +kernel

/-! ### Multiset lemmas -/

theorem map_eq_pair {α β : Type*} (f : α → β) (m : Multiset α) {b b' : β} (h : m.map f = {b, b'}) :
    ∃ c c', m = {c, c'} ∧ f c = b ∧ f c' = b' := by
  have hc : Multiset.card m = 2 := by simpa using congrArg Multiset.card h
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hc
  have h' : f x ::ₘ {f y} = b ::ₘ {b'} := by simpa using h
  rcases Multiset.cons_eq_cons.1 h' with ⟨h1, h2⟩ | ⟨h1, cs, h2, h3⟩
  · exact ⟨x, y, rfl, h1, Multiset.singleton_inj.1 h2⟩
  · have hcs : cs = 0 := by
      have := congrArg Multiset.card h2
      simpa using this
    subst hcs
    have e1 : f y = b := Multiset.singleton_inj.1 (by simpa using h2)
    have e2 : b' = f x := Multiset.singleton_inj.1 (by simpa using h3)
    exact ⟨y, x, Multiset.pair_comm x y, e1, e2.symm⟩

theorem map_eq_single {α β : Type*} (f : α → β) (m : Multiset α) {b : β} (h : m.map f = {b}) :
    ∃ c, m = {c} ∧ f c = b := Multiset.map_eq_singleton.1 h

/-- If `β = b₁ ::ₘ b₂ ::ₘ rest` has at most `2` elements then `rest = 0`. -/
theorem rest_zero (s : ASym) {b b' : S3 → Circle} {rest : Multiset (S3 → Circle)}
    (hs : s.β = b ::ₘ b' ::ₘ rest) : rest = 0 := by
  have h := s.card_le
  rw [hs] at h
  simp only [Multiset.card_cons] at h
  exact Multiset.card_eq_zero.1 (by omega)

theorem fwd_two (s : ASym) {b b' : S3 → Circle} {rest : Multiset (S3 → Circle)}
    (hs : s.β = b ::ₘ b' ::ₘ rest) :
    ∃ c c', mm (ψ s) = {c, c'} ∧ ch c = b ∧ ch c' = b' := by
  have hr := rest_zero s hs
  subst hr
  have h : (mm (ψ s)).map ch = {b, b'} := by
    rw [← β_eq, hs]; simp
  exact map_eq_pair ch _ h

theorem fwd_one (s : ASym) {b : S3 → Circle} (hs : s.β = b ::ₘ 0) :
    ∃ c, mm (ψ s) = {c} ∧ ch c = b := by
  have h : (mm (ψ s)).map ch = {b} := by
    rw [← β_eq, hs]; simp
  exact map_eq_single ch _ h


/-! ## The relation vectors, compared with the rows of the model's matrix -/

/-- The relation matrix of `BCModel 2 s3E` (the exported data, checked in `BC2S3` to be `relMatrix 26 11 S3rows`). -/
abbrev A : Matrix (Fin 26) (Fin 11) ℤ := toMat 26 11 Data.BCModelS3.A

theorem A_eq : A = relMatrix 26 11 BC.S3rows := BC.S3bc_A

/-- `v` is a row of the model's matrix. -/
abbrev Arow (i : Fin 26) : Fin 11 → ℤ := fun j => A i j

abbrev inRows (v : Fin 11 → ℤ) : Prop := ∃ i : Fin 26, Arow i = v

abbrev hasCol (m : Multiset (Fin 5)) : Prop := ∃ j, mm j = m

/-- (V): `(H,Y,β)` with `β = {c, c'}`, `c + c' = 0`. -/
abbrev okV (c c' : Fin 5) : Prop := hasCol {c, c'} ∧ ∀ x : S3, (val c x + val c' x) % 6 = 0
def vV (c c' : Fin 5) : Fin 11 → ℤ := e (ix {c, c'})

/-- (4.1): `({c,c}) - ({c})`. -/
abbrev okE (c : Fin 5) : Prop := hasCol {c, c} ∧ hasCol {c}
def vE (c : Fin 5) : Fin 11 → ℤ := e (ix {c, c}) - e (ix {c})

/-- (4.2) with `Θ₂ = 0`: `{c1,c2} - {c1-c2, c2} - {c1, c2-c1}`. -/
abbrev okB (c1 c2 : Fin 5) : Prop :=
  hasCol {c1, c2} ∧ c1 ≠ c2 ∧ csubOK c1 c2 (csub c1 c2) ∧ csubOK c2 c1 (csub c2 c1) ∧
    hasCol {csub c1 c2, c2} ∧ hasCol {c1, csub c2 c1}
def vB (c1 c2 : Fin 5) : Fin 11 → ℤ :=
  e (ix {c1, c2}) - e (ix {csub c1 c2, c2}) - e (ix {c1, csub c2 c1})

/-- (C): `s - s^g`. -/
abbrev okC (j : Fin 11) (g : S3) : Prop := hasCol ((mm j).map (cact g))
def vC (j : Fin 11) (g : S3) : Fin 11 → ℤ := e j - e (ix ((mm j).map (cact g)))

theorem inRows_V : ∀ c c' : Fin 5, okV c c' → inRows (vV c c') := by decide +kernel
theorem inRows_E : ∀ c : Fin 5, okE c → inRows (vE c) := by decide +kernel
theorem inRows_B : ∀ c1 c2 : Fin 5, okB c1 c2 → inRows (vB c1 c2) := by decide +kernel
theorem inRows_C : ∀ (j : Fin 11) (g : S3), okC j g → vC j g = 0 ∨ inRows (vC j g) := by decide +kernel

/-- Every row of the model's matrix is a (V), (4.1), (4.2) or (C) vector. -/
abbrev kindV (i : Fin 26) : Prop := ∃ c c', okV c c' ∧ Arow i = vV c c'
abbrev kindE (i : Fin 26) : Prop := ∃ c, okE c ∧ Arow i = vE c
abbrev kindB (i : Fin 26) : Prop := ∃ c1 c2, okB c1 c2 ∧ Arow i = vB c1 c2
abbrev kindC (i : Fin 26) : Prop := ∃ (j : Fin 11) (g : S3), okC j g ∧ Arow i = vC j g

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Every row of the model's matrix is a (V), (4.1), (4.2) or (C) vector. -/
theorem rows_cases : ∀ i : Fin 26, kindV i ∨ kindE i ∨ kindB i ∨ kindC i := by decide +kernel


/-! ## Row span of the model's matrix -/

theorem Arow_mem_rowSpan (i : Fin 26) : Arow i ∈ rowSpan A :=
  ⟨Pi.single i 1, by ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Arow]⟩

theorem inRows_mem {v : Fin 11 → ℤ} (h : inRows v) : v ∈ rowSpan A := by
  obtain ⟨i, rfl⟩ := h
  exact Arow_mem_rowSpan i

theorem rowSpan_le {N : Submodule ℤ (Fin 11 → ℤ)} (h : ∀ i, Arow i ∈ N) : rowSpan A ≤ N := by
  rintro _ ⟨y, rfl⟩
  have : y ᵥ* A = ∑ i, y i • Arow i := by
    ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Arow]
  rw [Matrix.vecMulLinear_apply, this]
  exact N.sum_mem fun i _ => N.smul_mem _ (h i)

/-! ## From the model's relation vectors to abstract relations (`⊇`) -/

noncomputable instance : Fintype (Subgroup S3) := Fintype.ofFinite _

theorem φ_β_pair (j : Fin 11) (c c' : Fin 5) (h : mm j = {c, c'}) :
    (φ j).β = ch c ::ₘ ch c' ::ₘ 0 := by
  rw [φ_β, h]; simp

theorem φ_β_single (j : Fin 11) (c : Fin 5) (h : mm j = {c}) : (φ j).β = ch c ::ₘ 0 := by
  rw [φ_β, h]; simp

theorem hh_of_mem (j : Fin 11) (c : Fin 5) (hc : c ∈ mm j) : hh j = cH c := (mm_hh' j c hc).symm

theorem ψ_ix (s : ASym) {m : Multiset (Fin 5)} (h : mm (ψ s) = m) : ψ s = ix m :=
  (ψ_eq_ix s).trans (congrArg ix h)

theorem bwd_V {c c' : Fin 5} (h : okV c c') :
    ∃ y ∈ (relBC true : Submodule ℤ (FreeSym S3 2)), fe y = vV c c' := by
  obtain ⟨⟨j, hj⟩, hp⟩ := h
  refine ⟨Finsupp.single (φ j) 1, Submodule.mem_sup_left
    (Rel.V (φ j) (ch c) (ch c') 0 (φ_β_pair j c c' hj) (ch_mul_eq_one.2 hp)).mem, ?_⟩
  rw [fe_single, ψ_φ, vV, ← hj, ix_mm]; rfl

theorem bwd_E {c : Fin 5} (h : okE c) :
    ∃ y ∈ (relBC true : Submodule ℤ (FreeSym S3 2)), fe y = vE c := by
  obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := h
  have hH : Hk (hh j') = Hk (hh j) := by
    rw [hh_of_mem j c (by rw [hj]; simp), hh_of_mem j' c (by rw [hj']; simp)]
  refine ⟨Finsupp.single (φ j) 1 - Finsupp.single (φ j') 1, Submodule.mem_sup_left
    (Rel.eq (φ j) (φ j') (ch c) 0 hH hH (φ_β_pair j c c hj) (φ_β_single j' c hj')).mem, ?_⟩
  rw [map_sub, fe_single, fe_single, ψ_φ, ψ_φ, vE, ← hj, ← hj', ix_mm, ix_mm]; rfl

theorem bwd_B {c1 c2 : Fin 5} (h : okB c1 c2) :
    ∃ y ∈ (relBC true : Submodule ℤ (FreeSym S3 2)), fe y = vB c1 c2 := by
  obtain ⟨⟨j, hj⟩, hne, hs1, hs2, ⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := h
  have m1 : c1 ∈ mm j := by rw [hj]; simp
  have m2 : c2 ∈ mm j := by rw [hj]; simp
  have hcH : cH c1 = cH c2 := (hh_of_mem j c1 m1).symm.trans (hh_of_mem j c2 m2)
  have hctx : B2Ctx (φ j) (φ j1) (φ j2) (ch c1) (ch c2) 0 ⊥ :=
    { hne := fun e => hne (ch_inj e)
      hs := φ_β_pair j c1 c2 hj
      hH₁ := by
        show Hk (hh j1) = Hk (hh j)
        rw [hh_of_mem j1 c2 (by rw [hj1]; simp), hh_of_mem j c2 m2]
      hY₁ := by
        show Hk (hh j1) = Hk (hh j)
        rw [hh_of_mem j1 c2 (by rw [hj1]; simp), hh_of_mem j c2 m2]
      hs₁ := by rw [φ_β, hj1, ← ch_sub.2 hs1]; simp
      hH₂ := by
        show Hk (hh j2) = Hk (hh j)
        rw [hh_of_mem j2 c1 (by rw [hj2]; simp), hh_of_mem j c1 m1]
      hY₂ := by
        show Hk (hh j2) = Hk (hh j)
        rw [hh_of_mem j2 c1 (by rw [hj2]; simp), hh_of_mem j c1 m1]
      hs₂ := by rw [φ_β, hj2, ← ch_sub.2 hs2]; simp
      hHb := by
        intro x
        rw [Subgroup.mem_bot]
        constructor
        · rintro rfl
          exact ⟨one_mem _, by simp [ch_apply, val_one]⟩
        · rintro ⟨hx, hxe⟩
          refine same_H_one c1 c2 hne hcH x ?_ ((ζ_pow_eq_iff _ _).1 hxe)
          have : idx x ∈ Hidx (hh j) := hx
          rwa [hh_of_mem j c1 m1] at this }
  have hrel := Rel.b2 (θ := true) hctx
  rw [theta_true_eq_zero_of_minimal hctx (S3_minimal _), sub_zero] at hrel
  refine ⟨_, Submodule.mem_sup_left hrel.mem, ?_⟩
  rw [map_sub, map_sub, fe_single, fe_single, fe_single, ψ_φ, ψ_φ, ψ_φ, vB, ← hj, ← hj1, ← hj2,
    ix_mm, ix_mm, ix_mm]; rfl

theorem bwd_C {j : Fin 11} {g : S3} (h : okC j g) :
    ∃ y ∈ (relBC true : Submodule ℤ (FreeSym S3 2)), fe y = vC j g := by
  obtain ⟨j', hj'⟩ := h
  have hconj : (φ j).conj g = φ j' := by
    obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.lt_of_succ_le (card_mm j).1)
    have hH : cSub g (Hk (hh j)) = Hk (hh j') := by
      have hc' : cact g c ∈ mm j' := by rw [hj']; exact Multiset.mem_map_of_mem _ hc
      rw [hh_of_mem j c hc, hh_of_mem j' _ hc']
      ext x; rw [mem_cSub, mem_Hk, mem_Hk]; exact cSub_Hk g c x
    refine Thm52.Sym.ext hH hH ?_
    show ((mm j).map ch).map (cF g) = (mm j').map ch
    rw [hj', Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => cF_ch g c
  refine ⟨Finsupp.single (φ j) 1 - Finsupp.single ((φ j).conj g) 1,
    Submodule.mem_sup_right (relC_mem g (φ j)), ?_⟩
  rw [map_sub, fe_single, fe_single, hconj, ψ_φ, ψ_φ, vC, ← hj', ix_mm]; rfl


/-! ## From abstract relations to rows of the model's matrix (`⊆`) -/

theorem fwd_V (s : ASym) {b b' : S3 → Circle} {rest : Multiset (S3 → Circle)}
    (hs : s.β = b ::ₘ b' ::ₘ rest) (hb : b * b' = 1) :
    (Pi.single (ψ s) (1 : ℤ) : Fin 11 → ℤ) ∈ rowSpan A := by
  obtain ⟨c, c', h1, rfl, rfl⟩ := fwd_two s hs
  have hok : okV c c' := ⟨⟨_, h1⟩, ch_mul_eq_one.1 hb⟩
  rw [ψ_ix s h1]
  exact inRows_mem (inRows_V c c' hok)

theorem fwd_E (s s' : ASym) {b : S3 → Circle} {rest : Multiset (S3 → Circle)}
    (hs : s.β = b ::ₘ b ::ₘ rest) (hs' : s'.β = b ::ₘ rest) :
    (Pi.single (ψ s) (1 : ℤ) - Pi.single (ψ s') (1 : ℤ) : Fin 11 → ℤ) ∈ rowSpan A := by
  have hr := rest_zero s hs
  subst hr
  obtain ⟨c, c', h1, rfl, h3⟩ := fwd_two s hs
  obtain ⟨c'', h2, h4⟩ := fwd_one s' hs'
  have e1 : c' = c := ch_inj h3
  have e2 : c'' = c := ch_inj h4
  rw [e1] at h1
  rw [e2] at h2
  have hok : okE c := ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  rw [ψ_ix s h1, ψ_ix s' h2]
  exact inRows_mem (inRows_E c hok)

theorem fwd_B {s s₁ s₂ : ASym} {b₁ b₂ : S3 → Circle} {rest : Multiset (S3 → Circle)} {Hb : Subgroup S3}
    (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) :
    (Pi.single (ψ s) (1 : ℤ) - Pi.single (ψ s₁) (1 : ℤ) - Pi.single (ψ s₂) (1 : ℤ) : Fin 11 → ℤ) ∈
      rowSpan A := by
  have hr := rest_zero s h.hs
  subst hr
  obtain ⟨c1, c2, h1, rfl, rfl⟩ := fwd_two s h.hs
  obtain ⟨x, y, h2, hx, hy⟩ := fwd_two s₁ h.hs₁
  obtain ⟨x', y', h3, hx', hy'⟩ := fwd_two s₂ h.hs₂
  have ey : y = c2 := ch_inj hy
  have ex' : x' = c1 := ch_inj hx'
  subst ey ex'
  have e1 : csub x' y = x := csub_spec _ _ _ (ch_sub.1 hx)
  have e2 : csub y x' = y' := csub_spec _ _ _ (ch_sub.1 hy')
  subst e1 e2
  have hne : x' ≠ y := fun e => h.hne (by rw [e])
  have hok : okB x' y := ⟨⟨_, h1⟩, hne, ch_sub.1 hx, ch_sub.1 hy', ⟨_, h2⟩, ⟨_, h3⟩⟩
  rw [ψ_ix s h1, ψ_ix s₁ h2, ψ_ix s₂ h3]
  exact inRows_mem (inRows_B x' y hok)

theorem fwd_C (s : ASym) (g : S3) :
    (Pi.single (ψ s) (1 : ℤ) - Pi.single (ψ (s.conj g)) (1 : ℤ) : Fin 11 → ℤ) ∈ rowSpan A := by
  have h : mm (ψ (s.conj g)) = (mm (ψ s)).map (cact g) := by
    refine Multiset.map_injective ch_inj ?_
    rw [← β_eq, Multiset.map_map]
    show s.β.map (cF g) = _
    rw [β_eq s, Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => cF_ch g c
  have hok : okC (ψ s) g := ⟨_, h⟩
  rw [ψ_ix (s.conj g) h]
  rcases inRows_C (ψ s) g hok with h0 | hr
  · have : (Pi.single (ψ s) (1 : ℤ) - Pi.single (ix ((mm (ψ s)).map (cact g))) (1 : ℤ) : Fin 11 → ℤ) = 0 := h0
    rw [this]; exact zero_mem _
  · exact inRows_mem hr

/-! ## The two submodules agree, and the bridge theorem -/

/-- **REVIEW (main statement of the bridge).**  Under the identification `fe` of `SC₂(S₃)` with `ℤ¹¹`
(column `j` = abstract symbol `φ j`), the abstract relation lattice of `BC₂(S₃)` — relations (C), (V), (4.1), (4.2)
with `Θ₂`, exactly R7's `relBC true` — is the row span of the relation matrix of the model `BCModel 2 s3E`. -/
theorem map_relBC_eq : (relBC true : Submodule ℤ (FreeSym S3 2)).map fe.toLinearMap = rowSpan A := by
  apply le_antisymm
  · rw [relBC, Submodule.map_sup, sup_le_iff]
    constructor
    · rw [relCore, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx : Rel true x := hx
      rw [LinearEquiv.coe_coe]
      cases hx with
      | V s b b' rest hs hb => rw [fe_single]; exact fwd_V s hs hb
      | eq s s' b rest hH hY hs hs' => rw [map_sub, fe_single, fe_single]; exact fwd_E s s' hs hs'
      | b2 h =>
        rw [theta_true_eq_zero_of_minimal h (S3_minimal _), sub_zero, map_sub, map_sub, fe_single,
          fe_single, fe_single]
        exact fwd_B h
    · rw [relC, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨x, ⟨g, s, rfl⟩, rfl⟩
      rw [LinearEquiv.coe_coe, map_sub, fe_single, fe_single]
      exact fwd_C s g
  · refine rowSpan_le fun i => ?_
    rcases rows_cases i with ⟨c, c', hok, he⟩ | ⟨c, hok, he⟩ | ⟨c1, c2, hok, he⟩ | ⟨j, g, hok, he⟩
    · obtain ⟨y, hy, hfy⟩ := bwd_V hok
      exact ⟨y, hy, hfy.trans he.symm⟩
    · obtain ⟨y, hy, hfy⟩ := bwd_E hok
      exact ⟨y, hy, hfy.trans he.symm⟩
    · obtain ⟨y, hy, hfy⟩ := bwd_B hok
      exact ⟨y, hy, hfy.trans he.symm⟩
    · obtain ⟨y, hy, hfy⟩ := bwd_C hok
      exact ⟨y, hy, hfy.trans he.symm⟩

/-- The abstract `BC₂(S₃) = SC₂(S₃)/(C,V,B2)` is isomorphic to `Coker A`, `A` the model's relation matrix. -/
noncomputable def abstractEquiv :
    (FreeSym S3 2 ⧸ (relBC true : Submodule ℤ (FreeSym S3 2))) ≃ₗ[ℤ] Coker A :=
  Submodule.Quotient.equiv _ _ fe map_relBC_eq

theorem presented_congr {rows : List SparseRow} {m n m' n' : ℕ} (hm : m' = m) (hn : n' = n) :
    Nonempty (PresentedGroup m n rows ≃+ PresentedGroup m' n' rows) := by
  subst hm hn; exact ⟨AddEquiv.refl _⟩

/-- **Stage 1 (bridge for `S₃`, `n = 2`).**  The abstract `BC₂(S₃)` (symbols `(H,Y,β)` with `H` a Mathlib subgroup and `β` a
multiset of Circle-valued characters; relations (C), (V), (4.1), (4.2) with `Θ₂`) is isomorphic, as an abelian group, to
the executable model `BCModel 2 s3E`.  The isomorphism sends the class of the abstract symbol `φ j` to the `j`-th
generator of the model. -/
theorem bridge_S3 :
    Nonempty ((FreeSym S3 2 ⧸ (relBC true : Submodule ℤ (FreeSym S3 2))) ≃+ BC.BCModel 2 BC.s3E) := by
  have h1 : Nonempty ((FreeSym S3 2 ⧸ (relBC true : Submodule ℤ (FreeSym S3 2))) ≃+
      Coker (relMatrix 26 11 BC.S3rows)) := by
    rw [← A_eq]
    exact ⟨abstractEquiv.toAddEquiv⟩
  obtain ⟨e1⟩ := h1
  obtain ⟨e2⟩ := presented_congr (rows := BC.S3rows) BC.S3_shape.1 BC.S3_shape.2
  exact ⟨e1.trans e2⟩

/-! ## Stage 2: composition with `BC2_S3` and R7's `theorem52`; sanity ties with the model -/

/-- **REVIEW (Stage 2).**  The abstract `BC₂(S₃)` is `ℤ/2` (bridge + the kernel-computed Smith form of the model). -/
theorem BC2_S3_abstract :
    Nonempty ((FreeSym S3 2 ⧸ (relBC true : Submodule ℤ (FreeSym S3 2))) ≃+ ZMod 2) := by
  obtain ⟨e⟩ := bridge_S3
  obtain ⟨e'⟩ := BC.BC2_S3
  exact ⟨e.trans e'⟩

/-- For `S₃` the relations of `BC` and `BC′` coincide literally (R7's `S3_relCore_eq`; (C) is common). -/
theorem relBC_true_eq_false : (relBC true : Submodule ℤ (FreeSym S3 2)) = relBC false := by
  rw [relBC, relBC, S3_relCore_eq]

/-- **REVIEW (Stage 2).**  `BC′₂(S₃) ≅ ℤ/2`, obtained through R7's Theorem 5.2 (`theorem52 : BC ≃ BC′`). -/
theorem BCprime2_S3_abstract :
    Nonempty ((FreeSym S3 2 ⧸ (relBC false : Submodule ℤ (FreeSym S3 2))) ≃+ ZMod 2) := by
  obtain ⟨e⟩ := BC2_S3_abstract
  exact ⟨theorem52.symm.toAddEquiv.trans e⟩

/-- The 11 symbols satisfy the paper's literal "`β` generates `H^∨`" (B1's `Sym.generates`). -/
theorem φ_generates (j : Fin 11) :
    Subgroup.closure (Pontryagin.charSet (φ j).H (φ j).β (φ j).isChr) = ⊤ := (φ j).generates

/-- The model's symbol of column `j`, rebuilt from the abstract dictionary. -/
def encode (j : Fin 11) : BC.Sym := ⟨Hidx (hh j), Hidx (hh j), (mmL j).map chrTab⟩

/-- **The dictionary is the model's:** the model's list `symbols 2` of `BCModel 2 s3E` is `encode 0, …, encode 10`
(`H`, `Y` index lists and the sorted lists of value tables of `β`). -/
theorem symbols_tie : (BC.s3E.tab.symbols 2 == (List.finRange 11).map encode) = true := by decide +kernel

/-- The five value tables are characters of the corresponding `Hidx` for the model's own `isHom` (exponent `6`). -/
theorem chrTab_isHom : BC.s3E.tab.exponent = 6 ∧
    ∀ c : Fin 5, BC.s3E.tab.isHom 6 (Hidx (cH c)) (chrTab c) = true := by decide +kernel

theorem Hidx_mem_subgroups : ∀ h : Fin 4, (Hidx h ∈ BC.s3E.tab.subgroups) := by decide +kernel


end SNFCert.Roadmap.BridgeS3

#print axioms SNFCert.Roadmap.BridgeS3.bridge_S3
#print axioms SNFCert.Roadmap.BridgeS3.BC2_S3_abstract
#print axioms SNFCert.Roadmap.BridgeS3.BCprime2_S3_abstract
#print axioms SNFCert.Roadmap.BridgeS3.symbols_tie
