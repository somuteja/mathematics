module

public import GaussianWalks.Formula
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace GaussianWalks
open Finset Filter Asymptotics

/-- Bernoulli's inequality bounds a+1 by (p^ε)^a with a constant required
only for the finitely many p below 2^(1/ε). -/
theorem divisor_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  let M := ⌈(2:ℝ)^ε⁻¹⌉₊
  let C := max 1 ((2:ℝ)^ε - 1)⁻¹
  have hC : 1 ≤ C := le_max_left ..
  have hpow : 1 < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  have aux (p a : ℕ) (hp : 2 ≤ p) :
      (a : ℝ)+1 ≤ (if p < M then C else 1) * ((p : ℝ)^a)^ε := by
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp
    have hpe := hpow.trans_le (Real.rpow_le_rpow (by norm_num) h₂ hε.le)
    rw [← Real.rpow_natCast_mul (by positivity),mul_comm (a : ℝ) ε,
      Real.rpow_mul_natCast (by positivity)]
    have hb := one_add_mul_le_pow (a := (p : ℝ)^ε-1) (by linarith) a
    rw [add_sub_cancel] at hb
    split
    next h =>
      have hc : 1 ≤ C*((p : ℝ)^ε - 1) := by
        have h : 1 ≤ C*((2:ℝ)^ε - 1) := by
          rw [← div_le_iff₀ (by linarith : 0 < (2:ℝ)^ε - 1),one_div]
          exact le_max_right ..
        exact h.trans (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_le_rpow (by norm_num) h₂ hε.le]) (by linarith))
      nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ C by linarith),
        mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) a)]
    next h =>
      have hl : (2:ℝ)^ε⁻¹ ≤ p := Nat.ceil_le.mp (not_lt.mp h)
      have ht := Real.rpow_le_rpow (by positivity) hl hε.le
      rw [Real.rpow_inv_rpow (by norm_num) hε.ne'] at ht
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
  refine ⟨C^M,fun n hn => ?_⟩
  have hN : (∏ p ∈ n.primeFactors, (p : ℝ)^n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hsmall : (n.primeFactors.filter (· < M)).card ≤ M :=
    (card_le_card (show n.primeFactors.filter (· < M) ⊆ range M from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range M).le
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  refine (prod_le_prod₀ (fun _ _ => by positivity)
    (fun p hp => aux p (n.factorization p) (Nat.prime_of_mem_primeFactors hp).two_le)).trans ?_
  rw [prod_mul_distrib,← prod_filter,prod_const,
    Real.finsetProd_rpow _ _ (by intros; positivity),hN]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hsmall) (by positivity)

theorem count_error {n : ℕ} (hn : 0 < n) :
    |((A n).ncard : ℝ) - 2*Real.sqrt (2*n)| ≤ (n.divisors.card : ℝ) + 4 := by
  have sub : smallDivisors n (full n) ⊆ n.divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hn.ne'⟩
  obtain ⟨h₁,h₂,h₃⟩ := full_bounds n
  have hc := count_at hn h₁ h₂ h₃
  have ht := fiber_le_two hn (full n+1)
  have hs := card_le_card sub
  have hl : cutoff n*2 ≤ (A n).ncard + n.divisors.card + 2 := by omega
  have hu : (A n).ncard ≤ cutoff n*2+3 := by omega
  obtain ⟨h,h'⟩ := sqrt_bounds n
  rw [abs_le]
  constructor
  · have : (cutoff n : ℝ)*2 ≤ ((A n).ncard : ℝ) + n.divisors.card + 2 := by exact_mod_cast hl
    linarith
  · have : ((A n).ncard : ℝ) ≤ (cutoff n : ℝ)*2+3 := by exact_mod_cast hu
    linarith [Nat.cast_nonneg (α := ℝ) n.divisors.card]

theorem corollary_2_7 {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => ((A n).ncard : ℝ) - 2*Real.sqrt (2*n)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^ε) := by
  obtain ⟨C,hC⟩ := divisor_bound hε
  refine isBigO_iff.mpr ⟨C+4,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)^ε)]
  have hpow := Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn) hε.le
  linarith [count_error hn,hC n hn]

end GaussianWalks
