module
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Proposition 2. Comparison with a telescoping difference gives a uniform error bound. -/

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace Gaps

def progression (k s n : ℝ) := ∑' m : ℕ, 1 / (n + k * m) ^ s

private lemma step {k s x : ℝ} (hk : 0 < k) (hs : 1 < s) (hx : 0 < x) :
    1 / (x + k) ^ s ≤ (x ^ (1-s) - (x+k) ^ (1-s)) / (k*(s-1)) ∧
    (x ^ (1-s) - (x+k) ^ (1-s)) / (k*(s-1)) ≤ 1 / x ^ s := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u : ℝ => u ^ (1-s)) ((1-s) * t ^ (-s)) t := by
    simpa only [show 1-s-1 = -s by ring] using
      (hasDerivAt_rpow_const (p := 1-s) (Or.inl ht.ne'))
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope _ (fun t => (1-s) * t ^ (-s))
    (show x < x+k by linarith)
    (fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (hx.trans ht.1))
  rw [add_sub_cancel_left, eq_div_iff hk.ne'] at he
  have h : (x ^ (1-s) - (x+k) ^ (1-s)) / (k*(s-1)) = c ^ (-s) := by
    rw [div_eq_iff (by positivity : k*(s-1) ≠ 0)]
    linear_combination he
  rw [h, one_div, one_div, ← rpow_neg hx.le, ← rpow_neg (show 0 ≤ x+k by positivity)]
  exact ⟨rpow_le_rpow_of_nonpos (hx.trans hc.1) hc.2.le (by linarith),
    rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)⟩

theorem progression_bounds {k s n : ℝ} (hk : 0 < k) (hs : 1 < s) (hn : 0 < n) :
    Summable (fun m : ℕ => 1 / (n + k*m) ^ s) ∧
    1 / (k*(s-1)) ≤ n ^ (s-1) * progression k s n ∧
    n ^ (s-1) * progression k s n ≤ 1 / (k*(s-1)) + 1/n := by
  let a (m : ℕ) := 1 / (n + k*m) ^ s
  let b (m : ℕ) := (n + k*m) ^ (1-s) / (k*(s-1))
  have h (m : ℕ) : a (m+1) ≤ b m - b (m+1) ∧ b m - b (m+1) ≤ a m := by
    simp only [a, b, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc, ← sub_div]
    exact step hk hs (by positivity)
  have hb : Tendsto b atTop (𝓝 0) := by
    have ht := tendsto_atTop_add_const_left atTop n
      (tendsto_natCast_atTop_atTop.const_mul_atTop hk)
    simpa [b, neg_sub] using ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp ht).div_const (k*(s-1))
  have hd : HasSum (fun m => b m - b (m+1)) (b 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => le_trans (by unfold a; positivity) (h m).1)]
    simp only [sum_range_sub']
    simpa using (tendsto_const_nhds (x := b 0)).sub hb
  have ha : Summable a := (summable_nat_add_iff 1).mp <|
    hd.summable.of_nonneg_of_le (fun m => by unfold a; positivity) (fun m => (h m).1)
  have hl := hd.summable.tsum_le_tsum (fun m => (h m).2) ha
  have hu := ((summable_nat_add_iff 1).mpr ha).tsum_le_tsum (fun m => (h m).1) hd.summable
  rw [hd.tsum_eq] at hl hu
  have hw := ha.sum_add_tsum_nat_add 1
  rw [sum_range_one] at hw
  have he : n ^ (s-1) * b 0 = 1 / (k*(s-1)) := by
    simp only [b, Nat.cast_zero, mul_zero, add_zero, ← mul_div_assoc, ← rpow_add hn,
      show s-1+(1-s) = 0 by ring, rpow_zero]
  have he' : n ^ (s-1) * a 0 = 1/n := by
    simp only [a, Nat.cast_zero, mul_zero, add_zero, rpow_sub_one hn.ne']
    have : 0 < n ^ s := by positivity
    field_simp
  refine ⟨ha, ?_, ?_⟩
  · rw [← he]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · rw [← he, ← he', ← mul_add]
    exact mul_le_mul_of_nonneg_left (show (∑' m, a m) ≤ b 0 + a 0 by linarith) (by positivity)

/-- Also valid as a limit over positive real starting points. -/
theorem proposition_2 {k s : ℝ} (hk : 0 < k) (hs : 1 < s) :
    Tendsto (fun n : ℝ => n ^ (s-1) * progression k s n) atTop (𝓝 (1 / (k*(s-1)))) := by
  have ht : Tendsto (fun n : ℝ => 1 / (k*(s-1)) + 1/n) atTop (𝓝 (1 / (k*(s-1)))) := by
    simpa [one_div] using (tendsto_const_nhds (x := 1 / (k*(s-1)))).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_gt_atTop 0).mono fun _ hn => (progression_bounds hk hs hn).2.1)
    ((eventually_gt_atTop 0).mono fun _ hn => (progression_bounds hk hs hn).2.2)

end Gaps
