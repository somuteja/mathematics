module
public import Coefficients.Divisors

/-! Primorials attain the logarithmic growth rate of the divisor function. -/
@[expose] public section
noncomputable section
open Real Filter Chebyshev
namespace Coefficients

theorem primorial_tendsto : Tendsto primorial atTop atTop := by
  apply tendsto_atTop_mono (f := fun n => (primorial n).divisors.card)
    (fun n => Nat.card_divisors_le_self _)
  exact tendsto_natCast_atTop_iff.mp (show Tendsto
    (fun k => ((primorial k).divisors.card : ℝ)) atTop atTop from D_tendsto)

private theorem theta_lower :
    ∀ᶠ k : ℕ in atTop, log 2 / 2 * k ≤ log (primorial k) := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  have h2 := log2pos
  have a := (logRatio.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (gt_mem_nhds (by positivity : 0 < log 2 / 8))
  have b := (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (C / (log 2 / 4)))
  filter_upwards [a,b,eventually_ge_atTop 8] with k h g hk
  have kp : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0 : ℝ) < k := by linarith
  change log k / k < log 2 / 8 at h
  change C / (log 2 / 4) ≤ √(k:ℝ) at g
  have e : C * √(k:ℝ) ≤ k * (log 2 / 4) := by
    have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp g)
      (sqrt_nonneg (k:ℝ))
    rw [mul_right_comm _ (log 2 / 4),mul_self_sqrt pos.le] at v
    exact v
  have l : log (k+1 : ℝ) ≤ log k + log 2 := by
    rw [← Real.log_mul pos.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have eq := theta_eq_log_primorial k
  rw [Nat.floor_natCast] at eq
  rw [← eq]
  linarith [psi_ge k,hC k,(div_lt_iff₀ pos).mp h,mul_le_mul_of_nonneg_right kp h2.le]

theorem divisor_lower {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (log 2 - δ) * log (primorial k) ≤
      log (D (primorial k)) * log (log (primorial k)) := by
  have l2 := log2pos
  have lim := (logNat.const_div_atTop (log (log 2 / 2))).eventually
    (lt_mem_nhds (by have := div_pos hd l2; linarith : -(δ/log 2) < 0))
  filter_upwards [lim,theta_lower,logNat.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0,primorial_tendsto.eventually (logLogNat.eventually
      (eventually_ge_atTop 0))] with k h a hk kp hl
  change -(δ/log 2) < log (log 2 / 2) / log k at h
  have lg := Real.log_le_log (by positivity) a
  rw [Real.log_mul (by positivity) (by positivity)] at lg
  have main : (log 2 - δ) * log k ≤ log 2 * log (log (primorial k)) := by
    have e := mul_lt_mul_of_pos_left ((lt_div_iff₀ hk).mp h) l2
    rw [← mul_assoc,mul_neg,mul_div_cancel₀ _ l2.ne'] at e
    linarith [mul_le_mul_of_nonneg_left lg l2.le]
  rw [D_primorial,Real.log_pow]
  by_cases lt : log 2 - δ < 0
  · exact (mul_nonpos_of_nonpos_of_nonneg lt.le (Real.log_natCast_nonneg _)).trans
      (mul_nonneg (by positivity) hl)
  have u := theta_le_pi_mul_log k
  rw [theta_eq_log_primorial,Nat.floor_natCast] at u
  exact (mul_le_mul_of_nonneg_left u (le_of_not_gt lt)).trans (by
    linarith [mul_le_mul_of_nonneg_left main (Nat.cast_nonneg (α := ℝ) k.primeCounting)])

end Coefficients
