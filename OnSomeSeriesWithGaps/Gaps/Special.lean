module
public import Gaps.Corollaries

/-! Special values in Corollaries 4 and 6. We use the Bernoulli polynomial
definition of the signed even Euler numbers. -/
@[expose] public section
noncomputable section
open Real
namespace Gaps

lemma beta_sum {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun n : ℕ => (-1 : ℝ)^n / (2*n+1 : ℝ)^s) (beta s) := by
  unfold beta
  rw [sub_eq_add_neg]
  apply HasSum.even_add_odd
  · refine (row_sum (k := 4) (by decide) hs 0).congr_fun fun n => ?_
    norm_num [pow_mul, term]
    ring
  · refine (row_sum (k := 4) (by decide) hs 2).neg.congr_fun fun n => ?_
    rw [pow_succ, pow_mul]
    norm_num [term]
    ring

lemma beta_sin {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun n : ℕ => 1 / (n : ℝ)^s * sin (2*π*n*(1/4))) (beta s) := by
  rw [← zero_add (beta s)]
  apply HasSum.even_add_odd
  · refine hasSum_zero.congr_fun fun n => ?_
    rw [show 2*π*((2*n : ℕ) : ℝ)*(1/4) = n*π by push_cast; ring, sin_nat_mul_pi, mul_zero]
  · refine (beta_sum hs).congr_fun fun n => ?_
    rw [show 2*π*((2*n+1 : ℕ) : ℝ)*(1/4) = π/2 + n*π by push_cast; ring,
      sin_add_nat_mul_pi, sin_pi_div_two]
    push_cast
    ring

/-- E₂ₚ = −4^(2p+1) B₂ₚ₊₁(1/4)/(2p+1), so E₀ = 1, E₂ = −1, E₄ = 5. -/
def eulerEven (p : ℕ) : ℝ :=
  -(4:ℝ)^(2*p+1) *
    ((Polynomial.bernoulli (2*p+1)).map (algebraMap ℚ ℝ)).eval (1/4) / (2*p+1)

lemma beta_odd {p : ℕ} (hp : 0 < p) :
    beta (2*p+1) = (-1)^p * π^(2*p) / (2*p).factorial * (eulerEven p * π / 4^(p+1)) := by
  rw [(beta_sin (by omega : 2 ≤ 2*p+1)).unique
    (hasSum_one_div_nat_pow_mul_sin hp.ne' (by norm_num : (1/4:ℝ) ∈ Set.Icc 0 1))]
  unfold eulerEven
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    pow_succ (-1 : ℝ), pow_succ (2*π), mul_pow, pow_mul (2 : ℝ), pow_succ (4 : ℝ),
    pow_succ (4 : ℝ), pow_mul (4 : ℝ), show (2:ℝ)^2 = 4 by norm_num,
    show ((4:ℝ)^2)^p = (4^p)^2 by rw [← pow_mul, mul_comm, pow_mul]]
  field_simp

lemma zeta_even {p : ℕ} (hp : 0 < p) :
    zeta (2*p) = -((-1)^p * π^(2*p) / (2*p).factorial) *
      (bernoulli (2*p) * (4:ℝ)^p / 2) := by
  rw [zeta_eq (by omega), (hasSum_zeta_nat hp.ne').tsum_eq, pow_succ,
    show (2:ℝ)^(2*p-1) = 4^p/2 by
      rw [eq_div_iff (by norm_num), ← pow_succ, Nat.sub_add_cancel (by omega), pow_mul]
      norm_num]
  ring

lemma eta_even {p : ℕ} (hp : 0 < p) :
    eta (2*p) = -((-1)^p * π^(2*p) / (2*p).factorial) *
      (bernoulli (2*p) * ((2:ℝ)^(2*p-1)-1)) := by
  rw [eta_value (by omega), zeta_even hp, show (2:ℝ)^(2*p-1) = 4^p/2 by
      rw [eq_div_iff (by norm_num), ← pow_succ, Nat.sub_add_cancel (by omega), pow_mul]
      norm_num, pow_mul (2:ℝ), show (2:ℝ)^2 = 4 by norm_num]
  field_simp
  ring

theorem corollary_4 {p : ℕ} (hp : 0 < p) :
    HasSum (row 4 (2*p+1)) ((1 - 1/4^(2*p+1)) * zeta (2*p+1) / 2 +
      (-1)^p * π^(2*p) / (4*(2*p).factorial) *
        (eulerEven p * π / 4^(p+1) - bernoulli (2*p) * (4:ℝ)^p / 2)) := by
  convert corollary_3 (by omega : 3 ≤ 2*p+1) using 1
  rw [Nat.add_sub_cancel, zeta_even hp, beta_odd hp]
  ring

theorem corollary_6 {p : ℕ} (hp : 0 < p) :
    OrderedSum (fun n => (-1)^n * row 4 (2*p+1) n)
      (((1 + 1/4^(2*p+1))/2 - 1/2^(2*p+1)) * zeta (2*p+1) +
      (-1)^p * π^(2*p) / (4*(2*p).factorial) *
        (eulerEven p * π / 4^(p+1) - bernoulli (2*p) * ((2:ℝ)^(2*p-1)-1))) := by
  convert corollary_5 (by omega : 2 ≤ 2*p+1) using 1
  rw [Nat.add_sub_cancel, eta_even hp, beta_odd hp]
  ring

end Gaps
