module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! The integer obstruction shared by Lemma 8 and Theorem 3. -/
@[expose] public section
namespace RamanujanFloors

noncomputable def root (k : ℕ) (x : ℝ) : ℝ := x ^ (k : ℝ)⁻¹

theorem root_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root k x :=
  Real.rpow_nonneg hx _

theorem root_pow {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) : root k x ^ k = x :=
  Real.rpow_inv_natCast_pow hx hk.ne'

theorem root_mono (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : root k x ≤ root k y :=
  Real.rpow_le_rpow hx h (by positivity)

theorem root_strict {k : ℕ} (hk : 0 < k) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    root k x < root k y :=
  Real.rpow_lt_rpow hx h (by positivity)

theorem root_scale {k : ℕ} (hk : 0 < k) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    root k (a^k * x) = a * root k x := by
  unfold root
  rw [Real.mul_rpow (by positivity) hx, Real.pow_rpow_inv_natCast ha hk.ne']

theorem root_two (x : ℝ) : root 2 x = Real.sqrt x := by
  simp [root, Real.sqrt_eq_rpow, one_div]

/-- The exponent of p is (k-1) times a positive integer strictly below k. -/
theorem not_power {l t p k : ℕ} (hl : 0 < l) (hk : 0 < k) (hp : p.Prime)
    (hd : p ∣ l) (hnd : ¬ p^k ∣ l) (ht : ¬ p ∣ t) (z : ℕ) :
    z^k ≠ l^(k-1)*t := by
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (dvd_zero _)
  have hm : 1 ≤ l.factorization p :=
    (hp.pow_dvd_iff_le_factorization hl.ne').mp (by simpa using hd)
  have hm' : l.factorization p < k :=
    lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization hl.ne').mpr hnd)
  intro e
  have h := congrArg (fun r : ℕ => r.factorization p) e
  simp only [Nat.factorization_mul (pow_ne_zero _ hl.ne') ht0, Nat.factorization_pow,
    add_apply, smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd ht,
    add_zero] at h
  have cop : k.Coprime (k-1) := (Nat.coprime_self_sub_right hk).mpr (by simp)
  have dv : k ∣ l.factorization p := cop.dvd_of_dvd_mul_left ⟨_, h.symm⟩
  exact hm'.not_ge (Nat.le_of_dvd hm dv)

/-- If the upper radicand is an integer but not a kth power, lowering
it by one cannot change the floor. -/
theorem predecessor {k A : ℕ} (hk : 0 < k) (hA : 0 < A) (h : ∀ z : ℕ, z^k ≠ A) :
    ⌊root k ((A : ℝ)-1)⌋ = ⌊root k A⌋ := by
  have hA' : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have ha := sub_nonneg.mpr hA'
  refine le_antisymm (Int.floor_mono (root_mono k ha (by linarith))) (Int.le_floor.mpr ?_)
  have hn := Int.floor_nonneg.mpr (root_nonneg k (Nat.cast_nonneg (α := ℝ) A))
  let z := ⌊root k A⌋.toNat
  have hz : (z : ℝ) = ↑⌊root k A⌋ := by
    exact_mod_cast Int.toNat_of_nonneg hn
  have hz' : (z : ℝ) ≤ root k A := hz.trans_le (Int.floor_le _)
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hz' k
  rw [root_pow hk (by positivity)] at hp
  have lt : z^k < A := lt_of_le_of_ne (by exact_mod_cast hp) (h z)
  rw [← hz]
  apply le_of_pow_le_pow_left₀ hk.ne' (root_nonneg k ha)
  rw [root_pow hk ha, le_sub_iff_add_le]
  exact_mod_cast (show z^k + 1 ≤ A from lt)

theorem scaled_mean {k : ℕ} (hk : 0 < k) {l : ℝ} (hl : 0 < l) (n s : ℝ) :
    l^k * (n + s/l) = l^(k-1) * (l*n+s) := by
  conv => lhs; rw [← Nat.sub_add_cancel hk, pow_succ]
  field_simp

end RamanujanFloors
