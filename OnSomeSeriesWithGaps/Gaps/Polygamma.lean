module
public import Gaps.Corollaries
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Identification of the series normalization with derivatives of log Γ.
Convexity and the functional equation first give a series for the difference of
two logarithmic derivatives. Differentiate locally on the positive real axis. -/

@[expose] public section
noncomputable section
open Real Filter Topology Finset Set
namespace Gaps

private def D := deriv (log ∘ Gamma)

private lemma log_diff {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (log ∘ Gamma) x :=
  (differentiableAt_Gamma (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m])).log
    (Gamma_pos_of_pos hx).ne'

private lemma D_step {x : ℝ} (hx : 0 < x) : D (x+1) = D x + 1/x := by
  have he : (fun t => (log ∘ Gamma) (t+1)) =ᶠ[𝓝 x] fun t => (log ∘ Gamma) t + log t := by
    filter_upwards [lt_mem_nhds hx] with t ht
    simp only [Function.comp_apply, Gamma_add_one ht.ne', log_mul ht.ne' (Gamma_pos_of_pos ht).ne',
      add_comm]
  have h := (log_diff (show 0 < x+1 by positivity)).hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const 1)
  have h' := (log_diff hx).hasDerivAt.add (Real.hasDerivAt_log hx.ne')
  unfold D
  simpa [Function.comp_def, h'.deriv, one_div] using h.deriv.symm.trans (he.deriv_eq.trans h'.deriv)

private lemma D_shift {x : ℝ} (hx : 0 < x) (n : ℕ) :
    D (x+n) = D x + ∑ j ∈ Finset.range n, 1 / (j+x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, D_step (by positivity), ih, sum_range_succ]
    ring

private lemma D_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => D (x+n) - D n) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_gt x
  have hmono : MonotoneOn D (Ioi 0) :=
    convexOn_log_Gamma.monotoneOn_deriv (fun _ h => log_diff h)
  have hb := tendsto_finsetSum (f := fun (j n : ℕ) => 1 / ((j : ℝ)+n)) (a := fun _ => 0)
    (Finset.range m) (fun j _ => by
      simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop (j : ℝ) tendsto_natCast_atTop_atTop)))
  rw [sum_const_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by positivity
    exact sub_nonneg.mpr (hmono hn' (by exact add_pos hx hn') (by linarith))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by positivity
    have h := hmono (show x+n ∈ Ioi (0:ℝ) from add_pos hx hn')
      (show (n : ℝ)+m ∈ Ioi (0:ℝ) from by simp; positivity) (by linarith)
    rw [D_shift hn' m] at h
    linarith

lemma hurwitz_summable {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun n : ℕ => 1 / (n+x)^s) := by
  simpa [add_comm x] using (progression_bounds (k := 1) (by norm_num)
    (by exact_mod_cast hs : 1 < (s : ℝ)) hx).1

private def diffTerm (n : ℕ) (x : ℝ) := 1 / (n+1 : ℝ) - 1 / (n+x)

private lemma diff_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (diffTerm n) (1 / (n+x)^2) x := by
  have h := (((hasDerivAt_id' x).const_add (n : ℝ)).inv (by positivity)).const_sub
    (1 / (n+1 : ℝ))
  unfold diffTerm; simpa [ one_div, Pi.inv_def, neg_div] using h

private lemma diff_series {x : ℝ} (hx : 0 < x) :
    Summable (fun n => diffTerm n x) ∧
    HasDerivAt (fun z => ∑' n, diffTerm n z) (∑' n : ℕ, 1 / (n+x)^2) x := by
  let a := min x 1 / 2
  have ha : 0 < a := by unfold a; positivity
  have hu := hurwitz_summable ha (by decide : 2 ≤ 2)
  have hd : ∀ n : ℕ, ∀ t ∈ Ioi a, HasDerivAt (diffTerm n) (1 / (n+t)^2) t :=
    fun n _ ht => diff_deriv n (ha.trans ht)
  have hb : ∀ n : ℕ, ∀ t ∈ Ioi a, ‖1 / (n+t)^2‖ ≤ 1 / (n+a)^2 := by
    intro n t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (le_of_lt ht) _) _)
  have h1 : (1 : ℝ) ∈ Ioi a := by unfold a; simp; linarith [min_le_right x 1]
  have h0 : Summable (fun n => diffTerm n 1) := by simp [diffTerm]
  have hx' : x ∈ Ioi a := by unfold a; simp; linarith [min_le_left x 1]
  exact ⟨summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    hd hb h1 h0 hx', hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    hd hb h1 h0 hx'⟩

private lemma D_eq {x : ℝ} (hx : 0 < x) : D x = D 1 + ∑' n, diffTerm n x := by
  have h := (D_limit one_pos).sub (D_limit hx)
  have t := h.add (tendsto_const_nhds (x := D x - D 1))
  simp only [sub_zero, zero_add] at t
  have he := tendsto_nhds_unique (diff_series hx).1.tendsto_sum_tsum_nat
    (t.congr' (show _ =ᶠ[atTop] fun N => ∑ n ∈ Finset.range N, diffTerm n x from by
      filter_upwards with N
      simp only [D_shift one_pos, D_shift hx, diffTerm, sum_sub_distrib]
      ring))
  linarith

private lemma hurwitz_deriv {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 2 ≤ s) :
    HasDerivAt (fun z : ℝ => ∑' n : ℕ, 1 / (n+z)^s)
      (-(s : ℝ) * ∑' n : ℕ, 1 / (n+x)^(s+1)) x := by
  have ha := half_pos hx
  have hu := (hurwitz_summable ha (by omega : 2 ≤ s+1)).mul_left (s : ℝ)
  have hd (n : ℕ) (t : ℝ) (ht : t ∈ Ioi (x/2)) :
      HasDerivAt (fun z : ℝ => 1 / (n+z)^s) (-(s:ℝ) * (1 / (n+t)^(s+1))) t := by
    have ht' := ha.trans ht
    have hn : 0 < n+t := by positivity
    have h := (((hasDerivAt_id' t).const_add (n : ℝ)).fun_pow s).inv (by positivity)
    simp only [Pi.inv_def, mul_one] at h
    simp only [one_div]
    convert h using 1
    rw [pow_succ, pow_sub₀ _ hn.ne' (show 1 ≤ s by omega), pow_one]
    field_simp
  rw [← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hd ?_
    (show x ∈ Ioi (x/2) from half_lt_self hx) (hurwitz_summable hx hs) (half_lt_self hx)
  intro n t ht
  rw [norm_mul, norm_neg, Real.norm_natCast, Real.norm_of_nonneg
    (by have := ha.trans ht; positivity : 0 ≤ 1 / (n+t)^(s+1))]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (le_of_lt ht) _) _)) (by positivity)

/-- The polygamma series is the indicated derivative, for every positive order. -/
theorem polygamma_eq_deriv {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    polygamma r x = iteratedDeriv (r+1) (log ∘ Gamma) x := by
  induction r, hr using Nat.le_induction generalizing x with
  | base =>
    have he : D =ᶠ[𝓝 x] (fun t => D 1 + ∑' n, diffTerm n t) := by
      filter_upwards [lt_mem_nhds hx] with t ht using D_eq ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    change _ = deriv D x
    rw [he.deriv_eq, ((diff_series hx).2.const_add (D 1)).deriv]
    norm_num [polygamma]
  | succ r hr ih =>
    have he : iteratedDeriv (r+1) (log ∘ Gamma) =ᶠ[𝓝 x] polygamma r := by
      filter_upwards [lt_mem_nhds hx] with t ht using (ih ht).symm
    rw [iteratedDeriv_succ, he.deriv_eq]
    unfold polygamma
    rw [((hurwitz_deriv hx (by omega : 2 ≤ r+1)).const_mul
      ((-1:ℝ)^(r+1)*r.factorial)).deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1:ℝ) (r+1)]
    ring

/-- The cubic answer using the third derivative in the introduction. -/
theorem cubic_logGamma {k : ℕ} (hk : 0 < k) :
    HasSum (row k 3) (zeta 3 + π^2/(6*k) + 1/(2*(k : ℝ)^4) *
      ∑ j ∈ Finset.range k, (j+1 : ℝ) * iteratedDeriv 3 (log ∘ Gamma) ((j+1 : ℝ)/k)) := by
  convert corollary_8 hk using 1
  congr 2
  exact sum_congr rfl fun j _ => by rw [polygamma_eq_deriv (by decide : 1 ≤ 2) (by positivity)]

end Gaps
