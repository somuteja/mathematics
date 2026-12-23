module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! The reciprocal sum in a reduced residue class. We use the pole estimate
from mathlib's proof of Dirichlet's theorem, removing the logarithmic weight
by dominated convergence. -/

namespace Practical
open ArithmeticFunction vonMangoldt Filter Topology Finset

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
private lemma weight_bound (a : ZMod q) {t : ℝ} (ht : t ∈ Set.Ioc 0 1) (n : ℕ) :
    ‖t * (residueClass a n / (n : ℝ) ^ (1 + t))‖ ≤
      (if n.Prime ∧ (n : ZMod q) = a then 1 / (n : ℝ) else 0) +
      (if n.Prime then 0 else residueClass a n) / n := by
  have ht0 := ht.1
  have hr := residueClass_nonneg a n
  rw [Real.norm_of_nonneg (by positivity)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc, Real.rpow_add hn', Real.rpow_one]
  by_cases hp : n.Prime
  · simp only [hp, true_and, ite_true, zero_div, add_zero]
    by_cases he : (n : ZMod q) = a
    · rw [ite_eq_left he, div_le_div_iff₀ (by positivity) hn', one_mul, mul_comm (n : ℝ)]
      apply mul_le_mul_of_nonneg_right _ hn'.le
      rw [Real.rpow_def_of_pos hn', mul_comm _ t]
      have h := mul_le_mul_of_nonneg_left ((residueClass_le a n).trans vonMangoldt_le_log) ht0.le
      linarith [Real.add_one_le_exp (t * Real.log n)]
    · simp [residueClass, Set.indicator, he]
  · simp only [hp, false_and, ite_false, zero_add]
    refine div_le_div₀ hr ?_ hn' ?_
    · exact mul_le_of_le_one_left hr ht.2
    · exact le_mul_of_one_le_right hn'.le (Real.one_le_rpow (by exact_mod_cast hn) ht0.le)

/-- Divergence of the unweighted reciprocal sum, including after any finite cutoff. -/
theorem progression_diverges (a : ZMod q) (ha : IsUnit a) (B : ℕ) :
    ¬ Summable (fun n : ℕ => if B < n ∧ n.Prime ∧ (n : ZMod q) = a
      then 1 / (n : ℝ) else 0) := by
  intro hs
  have h : Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a
      then 1 / (n : ℝ) else 0) := by
    apply hs.congr_atTop
    filter_upwards [eventually_gt_atTop B] with n hn
    simp [hn]
  let F := fun (t : ℝ) (n : ℕ) => t * (residueClass a n / (n : ℝ) ^ (1+t))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  have lim : Tendsto (fun t => ∑' n, F t n) (𝓝[>] 0) (𝓝 0) := by
    have hc (n : ℕ) : Tendsto (fun t => F t n) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      rcases n.eq_zero_or_pos with rfl|hn
      · simp [F]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have cc : Continuous (fun t => F t n) := by
        unfold F
        fun_prop (disch := intros; positivity)
      simpa [F] using cc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    simpa using tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => 0)
      (h.add (summable_residueClass_non_primes_div a)) hc
      (ht.mono fun _ h' => weight_bound a h')
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have lc : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const C
  have bad : (q.totient : ℝ)⁻¹ ≤ 0 + 0 := by
    apply ge_of_tendsto (lim.add lc)
    filter_upwards [ht] with t ht'
    obtain ⟨ht₀,ht₁⟩ := ht'
    have hh := mul_le_mul_of_nonneg_left (hC (x := 1 + t) ⟨by linarith, by linarith⟩) ht₀.le
    rw [add_sub_cancel_left, mul_sub, mul_div_cancel₀ _ ht₀.ne', ← tsum_mul_left] at hh
    exact sub_le_iff_le_add.mp hh
  have hpos : 0 < (q.totient : ℝ)⁻¹ := inv_pos.mpr (mod_cast q.totient.pos_of_neZero)
  linarith

theorem progression_product (a : ZMod q) (ha : IsUnit a) (B : ℕ) (C : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, B < p ∧ p.Prime ∧ (p : ZMod q) = a) ∧
      C < ∏ p ∈ s, (1 + 1 / (p : ℝ)) := by
  by_contra! hb
  apply progression_diverges a ha B
  apply summable_of_sum_le (c := C)
  · intro n
    simp only [Pi.zero_apply]
    split <;> positivity
  intro u
  rw [← sum_filter]
  let s := u.filter fun n => B < n ∧ n.Prime ∧ (n : ZMod q) = a
  refine le_trans ?_ (hb s fun p hp => (mem_filter.mp hp).2)
  change (∑ p ∈ s, 1 / (p : ℝ)) ≤ _
  clear_value s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    rw [sum_insert h, prod_insert h, add_mul, one_mul]
    have h1 : 1 ≤ ∏ n ∈ s, (1 + 1 / (n : ℝ)) :=
      Finset.one_le_prod₀ (fun n _ => by simp)
    nlinarith [show (0 : ℝ) ≤ 1 / p by positivity]

end Practical
