module

public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Int
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Section 2. Hermite's identity and the two series. -/
@[expose] public section
namespace RamanujanFloors
open Finset Filter

theorem hermite (x : ℝ) (n : ℕ) :
    ∑ i ∈ range n, ⌊x + i / (n : ℝ)⌋ = ⌊n * x⌋ :=
  Int.sum_floor_add_div x n

/-- Equation (1), valid even for real arguments. -/
theorem ramanujan1 (n : ℝ) :
    ⌊n / 3⌋ + ⌊(n + 2) / 6⌋ + ⌊(n + 4) / 6⌋ = ⌊n / 2⌋ + ⌊(n + 3) / 6⌋ := by
  have h := hermite (n / 6) 3
  have g := hermite (n / 6) 2
  norm_num [sum_range_succ] at h g
  rw [show n / 6 + 1 / 3 = (n + 2) / 6 by ring,
      show n / 6 + 2 / 3 = (n + 4) / 6 by ring, show 3 * (n / 6) = n / 2 by ring] at h
  rw [show n / 6 + 1 / 2 = (n + 3) / 6 by ring, show 2 * (n / 6) = n / 3 by ring] at g
  omega

/-- Corollary 4. The series has finite support, also when x is negative. -/
theorem corollary4 (x : ℝ) {n : ℕ} (hn : 1 < n) :
    HasSum (fun j : ℕ => ∑ i ∈ (range n).erase 0, ⌊x / (n : ℝ)^(j+1) + i / (n : ℝ)⌋)
      (if 0 ≤ x then ⌊x⌋ else ⌊x⌋ + 1) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let f (j : ℕ) := ⌊x / (n : ℝ)^j⌋
  have step (j : ℕ) :
      ∑ i ∈ (range n).erase 0, ⌊x / (n : ℝ)^(j+1) + i / (n : ℝ)⌋ = f j - f (j+1) := by
    have h := hermite (x / (n : ℝ)^(j+1)) n
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < n)),
      Nat.cast_zero, zero_div, add_zero,
      show (n : ℝ) * (x / (n : ℝ)^(j+1)) = x / (n : ℝ)^j by rw [pow_succ]; field_simp] at h
    exact eq_sub_of_add_eq (by rw [add_comm]; exact h)
  simp_rw [step]
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hn').eventually (eventually_gt_atTop |x|))
  have tail (j : ℕ) (hj : N ≤ j) : f j = if 0 ≤ x then 0 else -1 := by
    have h := abs_lt.mp (hN j hj)
    have hp : 0 < (n : ℝ)^j := by positivity
    split <;> apply Int.floor_eq_iff.mpr <;> constructor <;> norm_num
    · exact div_nonneg (by assumption) hp.le
    · exact (div_lt_iff₀ hp).2 (by linarith)
    · exact (le_div_iff₀ hp).2 (by linarith)
    · exact div_neg_of_neg_of_pos (by linarith) hp
  have hs : HasSum (fun j => f j - f (j+1)) (∑ j ∈ range N, (f j - f (j+1))) :=
    hasSum_sum_of_ne_finset_zero fun j hj => by
      have hj' := le_of_not_gt (mt mem_range.mpr hj)
      rw [tail j hj', tail (j+1) (by omega), sub_self]
  rw [sum_range_sub' f, tail N le_rfl] at hs
  split <;> rename_i hx <;> simpa [hx, f] using hs

/-- Corollary 5 (IMO 1968, Problem 6). -/
theorem corollary5 (m : ℕ) :
    HasSum (fun i : ℕ => ⌊((m : ℝ) + 2^i) / 2^(i+1)⌋) (m : ℤ) := by
  have h := corollary4 (m : ℝ) (n := 2) (by decide)
  norm_num [show (range 2).erase 0 = {1} by decide] at h
  have e (i : ℕ) : ((m : ℝ) + 2^i) / 2^(i+1) = (m : ℝ) / 2^(i+1) + 1/2 := by
    rw [pow_succ]; field_simp
  simp_rw [e]
  exact h

end RamanujanFloors
