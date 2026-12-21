module
public import Gaps.Polygamma
public import Gaps.Generating
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Connections with Mathlib's Riemann zeta function and the double sums of the paper. -/

@[expose] public section
noncomputable section
open Real Finset
namespace Gaps

theorem zeta_eq_riemannZeta {s : ℕ} (hs : 2 ≤ s) :
    (zeta s : ℂ) = riemannZeta s := by
  rw [zeta_nat_eq_tsum_of_gt_one hs, zeta_eq hs, Complex.ofReal_tsum]
  simp

theorem lerch_sum {s : ℕ} (hs : 2 ≤ s) {a : ℝ} (ha : 0 < a) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    HasSum (fun m : ℕ => y^m / (m+(a : ℂ))^s) (lerch y s a) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (hurwitz_summable ha hs) fun m => ?_
  rw [norm_div, norm_pow, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hy) (by positivity)

theorem F₂_eq {a : ℕ} (ha : 0 < a) (k s : ℕ) (x y : ℂ) :
    F₂ a k s x y = ∑' n : ℕ, ∑' m : ℕ, x^(n+1) * y^m / (a*(n+1 : ℂ) + k*m)^s := by
  unfold F₂ W
  refine tsum_congr fun n => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have ht : 1 ≤ a*(n+1) := Nat.mul_pos ha (by omega)
  unfold term
  rw [Nat.cast_add, Nat.cast_sub ht]
  push_cast
  ring

theorem F_eq (k s : ℕ) (x y : ℂ) :
    F k s x y = ∑' n : ℕ, ∑' m : ℕ, x^(n+1) * y^m / ((n+1 : ℂ) + k*m)^s := by
  simpa [F, F₂] using F₂_eq (by decide : 0 < 1) k s x y

/-- Answer to Problem 2.50(c), with the original double sum, Riemann zeta,
and the third derivative of log Gamma on the real axis. -/
theorem cubic_series {k : ℕ} (hk : 0 < k) :
    (∑' n : ℕ, ∑' m : ℕ, 1 / ((n+1 : ℝ) + k*m)^3) =
      (riemannZeta 3).re + π^2/(6*k) + 1/(2*(k : ℝ)^4) *
        ∑ j ∈ range k, (j+1 : ℝ) * iteratedDeriv 3 (log ∘ Gamma) ((j+1 : ℝ)/k) := by
  have hz := zeta_eq_riemannZeta (by decide : 2 ≤ 3)
  norm_num at hz
  rw [← hz, Complex.ofReal_re, ← (cubic_logGamma hk).tsum_eq]
  simp [row, term, add_assoc, add_comm, add_left_comm]

end Gaps
