module
public import Gaps.Generating

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Gaps

/-- On the zero set of the denominator of Proposition 1(a), every representation
of n+1 has the same weight. There are exactly 1 + ⌊n/k⌋ such representations. -/
theorem proposition_1a_diagonal {k s : ℕ} {x : ℂ} (hk : 0 < k) (hs : 3 ≤ s)
    (hx : ‖x‖ ≤ 1) :
    HasSum (fun n : ℕ => (↑(n/k) + 1 : ℂ) * x^(n+1) * term s n) (F k s x (x^k)) := by
  have hy : ‖x^k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  let b (n : ℕ) := x^(n+1) * W k s (x^k) n
  let c (n : ℕ) := (↑(n/k) : ℂ) * b n
  have hd (n : ℕ) : (↑(n/k) : ℝ) + 1 ≤ (n : ℝ)+1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n k) 1
  have hc : Tendsto c atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (row_decay hk hs)
    have hw := (W_sum hk (by omega : 2 ≤ s) hy n).norm_le_of_bounded
      (row_sum hk (by omega : 2 ≤ s) n) fun _ => term_bound hy _ _ _
    simp only [c, b, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_mul (by linarith [hd n])
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans hw)
      (by positivity) (by positivity)
  have ht := telescope c k hc
  rw [sum_eq_zero (fun j hj => show c j = 0 by
    simp [c, Nat.div_eq_of_lt (mem_range.mp hj)])] at ht
  have h := (F_sum hk hs hx hy).tendsto_sum_nat.add ht
  rw [add_zero] at h
  apply (hasSum_iff_tendsto_nat_of_summable_norm _).mpr
  · apply h.congr'
    filter_upwards with N
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [c, b, Nat.add_div_right _ hk, Nat.cast_add, Nat.cast_one,
      W_step hk (by omega : 2 ≤ s) hy n, show n+k+1 = k+(n+1) by omega, pow_add x k]
    ring
  · refine (term_sum (by omega : 2 ≤ s-1)).summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => ?_
    rw [mul_assoc, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (n+1 : ℝ) * term s n :=
        mul_le_mul (hd n) (term_bound hx _ _ _) (norm_nonneg _) (by positivity)
      _ = term (s-1) n := by
        unfold term
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ s by omega), pow_succ]
        field_simp

end Gaps
