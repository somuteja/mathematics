module

public import RamanujanFloors.Exceptions
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Data.Rat.Lemmas

/-! The Diophantine step. We specialize Ridout's theorem at the rational target 1.
Reduction of the fraction can only cancel powers of 3. Its numerator retains
exactly k-1 factors of 2, which also recovers k from the rational. -/
@[expose] public section
namespace RamanujanFloors

noncomputable def approxOne (n k : ℕ) : ℚ :=
  ((↑(2*n+1 : ℕ) : ℚ) * 2^(k-1)) / 3^k

private theorem norm_prime_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicNorm p ((p : ℚ)^k) = ((p : ℚ)^k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]

private theorem den_power (n k : ℕ) : ∃ j ≤ k, (approxOne n k).den = 3^j := by
  apply (Nat.dvd_prime_pow Nat.prime_three).mp
  have h := Rat.den_dvd (↑(2*n+1 : ℕ)*2^(k-1)) (3^k)
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  unfold approxOne
  push_cast
  exact_mod_cast h

theorem norm_num_two (n k : ℕ) :
    padicNorm 2 (approxOne n k).num = ((2 : ℚ)^(k-1))⁻¹ := by
  have ho := (padicNorm.nat_eq_one_iff (p := 2) (2*n+1)).mpr (by omega)
  have ht : ∀ j : ℕ, padicNorm 2 ((3 : ℚ)^j) = 1 := by
    intro j
    have he := (padicNorm.nat_eq_one_iff (p := 2) (3^j)).mpr
      (fun h => (by decide : ¬ (2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h))
    push_cast at he
    exact he
  have he : padicNorm 2 ((2 : ℚ)^(k-1)) = ((2 : ℚ)^(k-1))⁻¹ := by
    simpa using norm_prime_pow 2 (k-1)
  obtain ⟨j,_,hj⟩ := den_power n k
  rw [← Rat.mul_den_eq_num, padicNorm.mul, hj, Nat.cast_pow, Nat.cast_ofNat, ht, mul_one]
  unfold approxOne
  rw [padicNorm.div, ht, div_one, padicNorm.mul, ho, one_mul, he]

private theorem norm_den_three (n k : ℕ) :
    padicNorm 3 (approxOne n k).den = ((approxOne n k).den : ℚ)⁻¹ := by
  obtain ⟨j,_,hj⟩ := den_power n k
  rw [hj, Nat.cast_pow]
  exact norm_prime_pow 3 j

theorem approximation_injective :
    Set.InjOn (fun a : ℕ × ℕ => approxOne a.1 a.2) {a | Exceptional a.1 a.2} := by
  rintro ⟨n,k⟩ (hn : Exceptional n k) ⟨m,j⟩ (hm : Exceptional m j) (he : approxOne n k = approxOne m j)
  have h := norm_num_two n k
  rw [he, norm_num_two, inv_inj] at h
  have e : j-1 = k-1 := (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective h
  have ej : j = k := by have := hn.2.1; have := hm.2.1; omega
  subst j
  have hnm := (exception_form hn).trans (exception_form hm).symm
  exact Prod.ext (by exact_mod_cast hnm) rfl

private theorem approx_real {n k : ℕ} (hk : 1 < k) :
    (approxOne n k : ℝ) = (2*(n : ℝ)+1)/(2*(3/2 : ℝ)^k) := by
  unfold approxOne
  push_cast
  rw [div_pow, show (2 : ℝ)^k = 2^(k-1)*2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  field_simp

private theorem close_to_one {n k : ℕ} (h : Exceptional n k) :
    |1 - (approxOne n k : ℝ)| ≤ 1/(8*((3/2 : ℝ)^k)^2) := by
  obtain ⟨h1,h2⟩ := exception_close h
  rw [approx_real h.2.1, abs_sub_comm, div_sub_one (by positivity),
    abs_of_nonneg (div_nonneg h1 (by positivity))]
  field_simp
  linarith

private theorem height_estimate {n k : ℕ} (h : Exceptional n k) :
    max |((approxOne n k).num : ℝ)| ((approxOne n k).den : ℝ) ≤
      2*((approxOne n k).den : ℝ) := by
  have hl : 1 ≤ (3/2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have he := (close_to_one h).trans (show 1/(8*((3/2 : ℝ)^k)^2) ≤ 1 by
    rw [div_le_iff₀ (by positivity)]
    nlinarith)
  have hd : 0 < ((approxOne n k).den : ℝ) := by exact_mod_cast (approxOne n k).den_pos
  have hm : |(approxOne n k : ℝ)| ≤ 2 := by
    rw [abs_le] at he ⊢
    constructor <;> linarith
  rw [Rat.cast_def, abs_div, abs_of_pos hd, div_le_iff₀ hd] at hm
  exact max_le hm (by linarith)

private theorem fourth_root_bound {k : ℕ} (hk : 1 < k) {H : ℝ} (hp : 0 < H)
    (hu : H ≤ 2 * (3 : ℝ)^k) : H^((1 : ℝ)/4) ≤ (3/2 : ℝ)^k := by
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  have e : (H^((1 : ℝ)/4))^4 = H := by
    simpa [one_div] using Real.rpow_inv_natCast_pow hp.le (by decide : (4 : ℕ) ≠ 0)
  rw [e, ← pow_mul, mul_comm k, pow_mul,
    show (3/2 : ℝ)^4 = 27/16*3 by norm_num, mul_pow]
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (show (2 : ℝ) ≤ (27/16 : ℝ)^2 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) hk)

/-- The real inequality after both p-adic factors are evaluated. -/
private theorem estimate {k : ℕ} (hk : 1 < k) {D H E : ℝ} (hd : 0 < D) (hp : 0 < H)
    (hu : H ≤ 2*D) (hd' : D ≤ 3^k) (he : E ≤ 1/(8*((3/2 : ℝ)^k)^2)) :
    E * ((2 : ℝ)^(k-1))⁻¹ * D⁻¹ ≤ H^((-2 : ℝ) - 1/4) := by
  have hr := fourth_root_bound hk hp (hu.trans (by gcongr))
  rw [Real.rpow_sub hp, Real.rpow_neg hp.le, Real.rpow_two, ← one_div (H^2), ← div_mul_eq_div_div]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)) ?_
  simp only [← div_eq_mul_inv, ← div_mul_eq_div_div]
  refine div_le_div₀ zero_le_one le_rfl (by positivity) ?_
  calc
    H^2 * H ^ ((1 : ℝ)/4) ≤ (2*D)^2 * (3/2 : ℝ)^k := by gcongr
    _ = 4*D*(3/2 : ℝ)^k*D := by ring
    _ ≤ 4*D*(3/2 : ℝ)^k*3^k := by gcongr
    _ = _ := by
      rw [div_pow, show (2 : ℝ)^k = 2^(k-1)*2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp
      norm_num

/-- Every exception gives a solution to Ridout's inequality for ε = 1/4. -/
theorem ridout_bound {n k : ℕ} (h : Exceptional n k) :
    let q := approxOne n k
    |1 - (q : ℝ)| * (padicNorm 2 q.num : ℝ) * (padicNorm 3 q.den : ℝ) ≤
      (max |(q.num : ℝ)| q.den)^((-2 : ℝ) - 1/4) := by
  dsimp only
  rw [norm_num_two, norm_den_three]
  push_cast
  have hd : (0 : ℝ) < (approxOne n k).den := by exact_mod_cast (approxOne n k).den_pos
  obtain ⟨j,hj,hden⟩ := den_power n k
  apply estimate h.2.1 hd (lt_max_of_lt_right hd) (height_estimate h) _ (close_to_one h)
  rw [hden]
  exact_mod_cast pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) hj

end RamanujanFloors
