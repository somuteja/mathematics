module
public import Coefficients.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

/-! The logarithmic derivative linearizes products. Möbius inversion bounds its
coefficients uniformly in the cyclotomic index. -/
@[expose] public section
noncomputable section
open Finset PowerSeries ArithmeticFunction
namespace Coefficients

def factor (d : ℕ) : Seriesˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (normalized d : Series))
    by simp)).unit

def factors (s : Finset ℕ) := ∏ d ∈ s, factor d

theorem factors_val (s : Finset ℕ) :
    (factors s).val = ((∏ d ∈ s, normalized d : Polynomial ℤ) : Series) := by
  change (Units.coeHom Series) (∏ d ∈ s, factor d) =
    Polynomial.coeToPowerSeries.ringHom _
  rw [map_prod, map_prod]
  rfl

@[simp] theorem factors_zero (s : Finset ℕ) : coeff 0 (factors s).val = 1 := by
  simp [factors_val, Polynomial.coeff_zero_prod]

def trace (k : ℕ) (u : Seriesˣ) : ℤ := coeff k (derivative u.val * u⁻¹.val)

theorem trace_mul (k : ℕ) (u v : Seriesˣ) : trace k (u*v) = trace k u + trace k v := by
  unfold trace
  rw [Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv_rev,
    Units.val_mul, add_mul, mul_comm u.val, mul_mul_mul_comm, Units.mul_inv, mul_one,
    mul_mul_mul_comm v.val, Units.mul_inv, one_mul, map_add, add_comm]

theorem trace_sum (k : ℕ) (s : Finset ℕ) :
    trace k (factors s) = ∑ d ∈ s, trace k (factor d) := by
  unfold factors
  induction s using Finset.induction_on with
  | empty => simp [trace]
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, trace_mul, ih]

theorem recurrence (k : ℕ) (u : Seriesˣ) :
    coeff (k+1) u.val * (k+1 : ℤ) =
      ∑ i ∈ range (k+1), coeff i u.val * trace (k-i) u := by
  rw [← coeff_derivative, ← Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i u.val * trace j u)]
  unfold trace
  rw [← coeff_mul, mul_left_comm, Units.mul_inv, mul_one]

theorem linear (s : Finset ℕ) : coeff 1 (factors s).val = trace 0 (factors s) := by
  simpa using recurrence 0 (factors s)

private theorem block_eq (k : ℕ) {d : ℕ} (hd : 0 < d) :
    trace k (block d) - (if d ≤ k then trace (k-d) (block d) else 0) =
      -(if k = d-1 then (d : ℤ) else 0) := by
  have h : derivative (block d).val * (block d)⁻¹.val * (1 - X^d) =
      -((d : Series) * X^(d-1)) := by
    rw [← block_val hd, mul_assoc, Units.inv_mul, mul_one, block_val hd, map_sub,
      derivative_one, derivative_pow, derivative_X, mul_one, zero_sub]
  have e := congrArg (coeff k) h
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', map_neg, ← nsmul_eq_mul, map_nsmul,
    coeff_X_pow] at e
  simpa [trace] using e

private theorem block_bound (k : ℕ) {d : ℕ} (hd : 0 < d) :
    |trace k (block d)| ≤ if d ≤ k+1 then (d : ℤ) else 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have e := block_eq k hd
    by_cases h : d ≤ k
    · rw [ite_eq_left h, ite_eq_right (by omega), neg_zero, sub_eq_zero] at e
      rw [e, ite_eq_left (by omega)]
      exact (ih (k-d) (by omega)).trans (by split <;> omega)
    rw [ite_eq_right h, sub_zero] at e
    rw [e, abs_neg]
    split_ifs <;> simp only [abs_zero, Nat.abs_cast] <;> omega

theorem trace_formula (k : ℕ) {n : ℕ} (hn : 0 < n) :
    trace k (factor n) = ∑ d ∈ n.divisors, moebius (n/d) * trace k (block d) := by
  have h (m : ℕ) (hm : 0 < m) : ∑ i ∈ m.divisors, trace k (factor i) = trace k (block m) := by
    rw [← trace_sum]
    congr 1
    apply Units.ext
    rw [factors_val, normalized_prod hm, block_val hm]
    simp
  have e := sum_eq_iff_sum_mul_moebius_eq.mp h n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (Int.cast (moebius i) : ℤ) * trace k (block j))] at e
  simpa using e.symm

theorem trace_bound (k : ℕ) {n : ℕ} (hn : 0 < n) :
    |trace k (factor n)| ≤ (k+1 : ℤ)^2 := by
  rw [trace_formula k hn]
  refine (abs_sum_le_sum_abs ..).trans ?_
  let s := n.divisors.filter (· ≤ k+1)
  have hs : s ⊆ Ioc 0 (k+1) := fun i hi =>
    mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  calc
    _ ≤ ∑ d ∈ n.divisors, if d ≤ k+1 then (k+1 : ℤ) else 0 := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right abs_moebius_le_one (abs_nonneg _)).trans
      rw [one_mul]
      exact (block_bound k (Nat.pos_of_mem_divisors hd)).trans (by split <;> omega)
    _ = ∑ _ ∈ s, (k+1 : ℤ) := (sum_filter ..).symm
    _ ≤ ∑ _ ∈ Ioc 0 (k+1), (k+1 : ℤ) := sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
    _ = _ := by simp [sq]

theorem trace_zero {n : ℕ} (hn : 0 < n) : trace 0 (factor n) = -moebius n := by
  rw [trace_formula 0 hn, sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hn.ne')]
  · have e := block_eq 0 (d := 1) (by decide)
    simp at e
    simp [e]
  intro d hd ne
  have hp := Nat.pos_of_mem_divisors hd
  have h := block_bound 0 hp
  rw [ite_eq_right (by omega)] at h
  rw [abs_nonpos_iff.mp h, mul_zero]

end Coefficients
