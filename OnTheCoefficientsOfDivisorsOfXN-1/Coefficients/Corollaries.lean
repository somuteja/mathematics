module
public import Coefficients.Primorial

/-! Both little-o statements, with the full error absorbed into the exponent. -/
@[expose] public section
noncomputable section
open Real Filter
namespace Coefficients

def rate (n : ℕ) : ℝ := log (D n) * log (log n) / log n

private theorem upper_error :
    Tendsto (fun n => max (rate n - log 2) 0) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun n =>
    hx.trans_le (le_max_right ..),fun x hx => ?_⟩
  filter_upwards [divisor_upper (half_pos hx),logNat.eventually (eventually_gt_atTop 0)]
    with n h hn
  have e : rate n ≤ log 2 + x/2 := (div_le_iff₀ hn).mpr h
  exact max_lt (by linarith) hx

private theorem lower_error :
    Tendsto (fun k => max (log 2 - rate (primorial k)) 0) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun k =>
    hx.trans_le (le_max_right ..),fun x hx => ?_⟩
  filter_upwards [divisor_lower (half_pos hx),
    (logNat.comp primorial_tendsto).eventually (eventually_gt_atTop 0)] with k h hk
  have e : log 2 - x/2 ≤ rate (primorial k) := (le_div_iff₀ hk).mpr h
  exact max_lt (by linarith) hx

def scaleError (C : ℝ) (n : ℕ) := log C * (log (log n) / log n)

theorem scale_limit (C : ℝ) : Tendsto (scaleError C) atTop (nhds 0) := by
  unfold scaleError; simpa [Function.comp_def] using (logRatio.comp logNat).const_mul (log C)

private theorem rewrite_power (r : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * D n ^ r =
      (n:ℝ) ^ (((r:ℝ) * rate n + scaleError C n) / log (log n)) := by
  filter_upwards [eventually_gt_atTop 0,logNat.eventually (eventually_gt_atTop 0),
    logLogNat.eventually (eventually_gt_atTop 0)] with n hn hl hll
  have dp : 0 < D n := by linarith [D_one hn]
  have np : (0:ℝ) < n := by positivity
  rw [Real.rpow_def_of_pos np,← Real.log_injOn_pos.eq_iff (by
    exact show 0 < C * D n ^ r by positivity) (by exact exp_pos _),Real.log_mul hC.ne'
      (by positivity),Real.log_pow,Real.log_exp]
  unfold rate scaleError
  field_simp
  ring

theorem corollary_4_2 (r : ℕ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, H r n ≤
        (n:ℝ) ^ (((r:ℝ) * log 2 + ε n) / log (log n)) := by
  obtain ⟨c,hc,h⟩ := theorem_4_1 r
  let C := leading r + c
  have cp := add_pos (leading_pos r) hc
  refine ⟨fun n => r * max (rate n - log 2) 0 + scaleError C n,?_,?_⟩
  · simpa using (upper_error.const_mul (r:ℝ)).add (scale_limit C)
  filter_upwards [eventually_gt_atTop 0,rewrite_power r cp,
    logLogNat.eventually (eventually_ge_atTop 0)] with n hn eq hl
  calc
    H r n ≤ C * D n ^ r := by
      unfold C
      rw [add_mul]
      exact (h n hn).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (D_one hn) (Nat.sub_le ..)) hc.le))
    _ ≤ _ := by
      unfold C
      rw [eq]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      apply div_le_div_of_nonneg_right _ hl
      linarith [mul_le_mul_of_nonneg_left (le_max_left (rate n - log 2) 0)
        (Nat.cast_nonneg (α := ℝ) r)]

private theorem lower_scale (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      C * D (primorial k) ^ r ≤ H r (primorial k) := by
  cases r with
  | zero =>
    refine ⟨1,one_pos,Eventually.of_forall fun k => ?_⟩
    simpa [A_eq] using le_H 0 (Finset.empty_subset (primorial k).divisors)
  | succ r =>
    obtain ⟨c,hc,h⟩ := squarefree_lower (r+1)
    have hp := half_pos (leading_pos (r+1))
    refine ⟨_,hp,?_⟩
    filter_upwards [primorial_tendsto.eventually (eventually_gt_atTop 1),
      D_tendsto.eventually (eventually_ge_atTop (c / (leading (r+1) / 2)))]
      with k hk hd
    apply le_trans _ (h _ hk (squarefree_primorial _))
    rw [Nat.add_sub_cancel,pow_succ]
    have a := (div_le_iff₀ hp).mp hd
    have dp : 0 ≤ D (primorial k) := by unfold D; positivity
    linarith [mul_le_mul_of_nonneg_right a (pow_nonneg dp r)]

theorem corollary_4_4 (r : ℕ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ᶠ k : ℕ in atTop, (primorial k : ℝ) ^
        (((r:ℝ) * log 2 + ε k) / log (log (primorial k))) ≤ H r (primorial k) := by
  obtain ⟨C,hc,h⟩ := lower_scale r
  refine ⟨fun k => scaleError C (primorial k) - r * max (log 2 - rate (primorial k)) 0,?_,?_⟩
  · simpa [Function.comp_def] using ((scale_limit C).comp primorial_tendsto).sub
      (lower_error.const_mul (r:ℝ))
  filter_upwards [h,primorial_tendsto.eventually (rewrite_power r hc),
    (logLogNat.comp primorial_tendsto).eventually (eventually_ge_atTop 0)] with k hk eq hl
  apply le_trans _ hk
  rw [eq]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast
    (primorial_pos k : 1 ≤ primorial k))
  apply div_le_div_of_nonneg_right _ hl
  linarith [mul_le_mul_of_nonneg_left (le_max_left (log 2 - rate (primorial k)) 0)
    (Nat.cast_nonneg (α := ℝ) r)]

end Coefficients
