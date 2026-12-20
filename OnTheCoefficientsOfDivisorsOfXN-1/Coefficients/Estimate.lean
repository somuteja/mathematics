module
public import Coefficients.Traces

/-! Uniform estimate for the error in the leading term. -/
@[expose] public section
noncomputable section
open Finset PowerSeries
namespace Coefficients

/-- Coefficient of the normalized product, cast to ℝ. -/
def A (s : Finset ℕ) (k : ℕ) : ℝ := (coeff k (factors s).val : ℤ)

/-- Coefficient of the logarithmic derivative of the product. -/
def T (s : Finset ℕ) (k : ℕ) : ℝ := trace k (factors s)

/-- The number of positive divisors, cast to ℝ. -/
def D (n : ℕ) : ℝ := n.divisors.card

theorem D_one {n : ℕ} (hn : 0 < n) : 1 ≤ D n := by
  unfold D
  exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩

theorem T_bound (k : ℕ) {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.divisors) :
    |T s k| ≤ (k+1 : ℝ)^2 * D n := by
  unfold T D
  rw [trace_sum, mul_comm]
  norm_cast
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, (k+1 : ℤ)^2 := sum_le_sum fun i hi =>
      trace_bound k (Nat.pos_of_mem_divisors (hs hi))
    _ ≤ ∑ _ ∈ n.divisors, (k+1 : ℤ)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = _ := by simp

theorem step (s : Finset ℕ) (k : ℕ) :
    A s (k+1) * (k+1 : ℝ) =
      ∑ i ∈ range (k+1), A s i * T s (k-i) := by
  unfold A T
  exact_mod_cast recurrence k (factors s)

private theorem crude (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ s ⊆ n.divisors, |A s r| ≤ C * D n ^ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
  cases r with
  | zero => exact ⟨1,by norm_num,by simp [A]⟩
  | succ k =>
    choose C hc hb using fun i : ↥(range (k+1)) => ih i (mem_range.mp i.property)
    refine ⟨∑ i : ↥(range (k+1)), C i * ((k-i.val : ℕ)+1 : ℝ)^2,
      sum_nonneg (fun i _ => mul_nonneg (hc i) (sq_nonneg _)), ?_⟩
    intro n hn s hs
    have hd := D_one hn
    have hp : 0 ≤ D n := by linarith
    calc
      _ ≤ |A s (k+1) * (k+1 : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k+1 : ℝ))]
        exact le_mul_of_one_le_right (abs_nonneg _) (by simp)
      _ ≤ _ := by
        rw [step, ← sum_attach, sum_mul]
        refine (abs_sum_le_sum_abs ..).trans ?_
        rw [attach_eq_univ]
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        apply (mul_le_mul (hb i n hn s hs) (T_bound _ hs) (abs_nonneg _)
          (mul_nonneg (hc i) (by positivity))).trans
        rw [mul_mul_mul_comm, ← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (Nat.succ_le_succ
          (Nat.le_of_lt_succ (mem_range.mp i.property)))) (mul_nonneg (hc i) (sq_nonneg _))

private theorem remainder (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0 < n → ∀ s ⊆ n.divisors,
      |A s (k+1) * (k+1 : ℝ) - A s k * T s 0| ≤ B * D n ^ k := by
  choose C hc hb using crude
  refine ⟨∑ i ∈ range k, C i * ((k-i : ℕ)+1 : ℝ)^2,
    sum_nonneg (fun i _ => mul_nonneg (hc i) (sq_nonneg _)), ?_⟩
  intro n hn s hs
  rw [step, sum_range_succ, Nat.sub_self, add_sub_cancel_right, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  have hd := D_one hn
  have hp : 0 ≤ D n := by linarith
  rw [abs_mul]
  apply (mul_le_mul (hb i n hn s hs) (T_bound _ hs) (abs_nonneg _)
    (mul_nonneg (hc i) (by positivity))).trans
  rw [mul_mul_mul_comm, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (mem_range.mp hi))
    (mul_nonneg (hc i) (sq_nonneg _))

/-- In the derivative recurrence, only T₀ can contribute to the leading term. -/
theorem estimate (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ s ⊆ n.divisors,
      |(r.factorial : ℝ) * A s r - T s 0 ^ r| ≤ C * D n ^ (r-1) := by
  induction r with
  | zero => exact ⟨0, le_rfl, by simp [A]⟩
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      exact ⟨0,le_rfl,by simp [A,T,linear]⟩
    obtain ⟨C,hc,h⟩ := ih
    obtain ⟨B,hb,g⟩ := remainder k
    refine ⟨k.factorial * B + C, by positivity, fun n hn s hs => ?_⟩
    have hd := D_one hn
    have hp : 0 ≤ D n := by linarith
    have ht : |T s 0| ≤ D n := by simpa using T_bound 0 hs
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
      Nat.add_sub_cancel]
    calc
      _ = |(k.factorial : ℝ) * (A s (k+1) * (k+1 : ℝ) - A s k * T s 0) +
          (k.factorial * A s k - T s 0 ^ k) * T s 0| := by congr 1; ring
      _ ≤ _ := by
        apply (abs_add_le ..).trans
        rw [abs_mul, abs_mul, Nat.abs_cast, add_mul (↑k.factorial * B) C, mul_assoc]
        refine add_le_add (mul_le_mul_of_nonneg_left (g n hn s hs) (by positivity)) ?_
        apply (mul_le_mul (h n hn s hs) ht (abs_nonneg _) (by positivity)).trans
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]

end Coefficients
