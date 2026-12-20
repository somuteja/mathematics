module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.FieldSimp

/-! An elementary upper bound for the sum of reciprocals of primes. -/
@[expose] public section
noncomputable section
open Finset Real Chebyshev
namespace DivisorDensity

def primeSum (N : ℕ) : ℝ := ∑ p ∈ N.primesLE, (p : ℝ)⁻¹

private theorem dyadic_step (j : ℕ) (hj : 0 < j) :
    primeSum (2^(j+1)) ≤ primeSum (2^j) + 4 * (j : ℝ)⁻¹ := by
  let s := (2^(j+1) : ℕ).primesLE
  let t := (2^j : ℕ).primesLE
  have sub : t ⊆ s := fun p hp => Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (Nat.mem_primesLE.mp hp).2⟩
  have hl : 0 < log 2 := log_pos (by norm_num)
  have step : ((2:ℝ)^j * (j * log 2)) * (∑ p ∈ s \ t, (p : ℝ)⁻¹) ≤
      log 4 * (2:ℝ)^(j+1) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ s \ t, log p := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
        have h : 2^j < p := lt_of_not_ge fun h =>
          ht (Nat.mem_primesLE.mpr ⟨h,(Nat.mem_primesLE.mp hs).2⟩)
        have h' : (2:ℝ)^j < p := by exact_mod_cast h
        have hp' : (0:ℝ) < p := lt_trans (by positivity) h'
        rw [← div_eq_mul_inv, div_le_iff₀ hp', mul_comm (log _), ← log_pow]
        exact mul_le_mul h'.le (log_le_log (by positivity) h'.le)
          (log_nonneg (one_le_pow₀ (by norm_num))) hp'.le
      _ ≤ ∑ p ∈ s, log p := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun i _ _ => log_natCast_nonneg i)
      _ ≤ _ := by
        unfold s
        rw [← theta_eq_sum_primesLE_log]
        simpa using (theta_le_log4_mul_x (x := ((2^(j+1) : ℕ) : ℝ)) (by positivity))
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have bd : (∑ p ∈ s \ t, (p : ℝ)⁻¹) ≤ 4 * (j : ℝ)⁻¹ := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^j * (j * log 2) by positivity)
    refine step.trans_eq ?_
    rw [h4, pow_succ]
    field_simp
    ring
  rw [sum_sdiff_eq_sub sub] at bd
  exact (sub_le_iff_le_add'.mp bd)

private theorem dyadic (j : ℕ) : primeSum (2^(j+1)) ≤ 1 + 4 * (harmonic j : ℝ) := by
  induction j with
  | zero =>
    have h : Nat.primesLE 2 = {2} := by decide
    norm_num [primeSum, h]
  | succ j ih =>
    have H := dyadic_step (j+1) (by omega)
    rw [harmonic_succ]
    push_cast at *
    linarith

theorem primeSum_le {N : ℕ} (hN : 2 ≤ N) :
    primeSum N ≤ 9 + 4 * log (log N) := by
  let j := Nat.log 2 N
  have hj : 0 < j := Nat.log_pos (by decide) hN
  have h : primeSum N ≤ primeSum (2^(j+1)) := by
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le,
        (Nat.mem_primesLE.mp hp).2⟩) (fun _ _ _ => by positivity)
  have hl : (j : ℝ) * log 2 ≤ log N := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hj' : (0:ℝ) < j := by positivity
  have hm : (j : ℝ) ≤ 2 * log N := by nlinarith [log_two_gt_d9]
  have ht := log_le_log hj' hm
  rw [log_mul (by norm_num) (by linarith : log N ≠ 0)] at ht
  linarith [dyadic j, harmonic_le_one_add_log j, log_two_lt_d9]

end DivisorDensity
