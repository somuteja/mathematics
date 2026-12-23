module

public import GaussianWalks.Count
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace GaussianWalks
open Finset

noncomputable def threshold (n : ℕ) : ℝ := ((n : ℝ)+1) / (Real.sqrt (2*n)+1)

/-- Number of positive integers strictly below the paper's threshold. -/
noncomputable def full (n : ℕ) := ⌈threshold n⌉₊ - 1

theorem sqrt_bounds (n : ℕ) :
    (cutoff n : ℝ) ≤ Real.sqrt (2*n) ∧ Real.sqrt (2*n) < (cutoff n : ℝ)+1 := by
  obtain ⟨hl,hu⟩ := cutoff_bounds n
  rw [Real.le_sqrt (by positivity) (by positivity),Real.sqrt_lt (by positivity) (by positivity),
    sq,sq]
  exact_mod_cast And.intro hl hu

theorem threshold_bounds (n : ℕ) :
    (full n : ℝ) < threshold n ∧ threshold n ≤ (full n : ℝ)+1 := by
  have hp : 0 < threshold n := by unfold threshold; positivity
  have he : full n + 1 = ⌈threshold n⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr hp)
  have he' : (full n : ℝ)+1 = ⌈threshold n⌉₊ := by exact_mod_cast he
  constructor
  · linarith [Nat.ceil_lt_add_one hp.le]
  · rw [he']; exact Nat.le_ceil _

theorem full_bounds (n : ℕ) :
    full n * (cutoff n + 1) ≤ n ∧ 2 * full n ≤ cutoff n + 1 ∧
    cutoff n ≤ 2 * full n + 2 := by
  obtain ⟨hl,hu⟩ := sqrt_bounds n
  obtain ⟨h₁,h₂⟩ := threshold_bounds n
  have hp : 0 < Real.sqrt (2*n)+1 := by positivity
  rw [threshold,lt_div_iff₀ hp] at h₁
  rw [threshold,div_le_iff₀ hp] at h₂
  have hf : (full n : ℝ)*(cutoff n + 1 : ℝ) < n+1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (full n)]
  have hf' : full n * (cutoff n + 1) < n+1 := by exact_mod_cast hf
  refine ⟨by omega,?_,?_⟩
  · have := (cutoff_bounds n).2
    by_contra! h
    nlinarith
  · have hh : (cutoff n : ℝ) < 2*(full n : ℝ)+3 := by
      have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ)*n by positivity)
      by_contra! hw
      nlinarith [mul_nonneg (sub_nonneg.mpr (hw.trans hl)) hp.le]
    have : cutoff n < 2 * full n + 3 := by exact_mod_cast hh
    omega

noncomputable def theta (n : ℕ) := (fiber n (full n+1)).card

theorem quotient_upper {n d : ℕ} (hd : cutoff n < d) :
    (quotient n d : ℝ) < Real.sqrt (2*n)/2 + 1/2 := by
  have hd' : Real.sqrt (2*n) < (d : ℝ) :=
    (sqrt_bounds n).2.trans_le (by exact_mod_cast hd)
  have hq : 2*(quotient n d*d) ≤ 2*n+d := by
    have h : quotient n d*d ≤ n+d/2 := Nat.div_mul_le_self _ _
    omega
  have hq' : 2*((quotient n d : ℝ)*d) ≤ 2*(n : ℝ)+d := by exact_mod_cast hq
  have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ)*n by positivity)
  have hn : 0 < n ∨ n = 0 := by omega
  rcases hn with hn|rfl
  · have ht : 0 < Real.sqrt (2*n) := by positivity
    by_contra! hw
    nlinarith [mul_pos (sub_pos.mpr hd') ht, mul_nonneg (sub_nonneg.mpr hw)
      (Nat.cast_nonneg (α := ℝ) d)]
  · simp [quotient, Nat.div_eq_of_lt (show d/2 < d by omega)]

/-- The boundary term counts only unavoidable differences. -/
theorem theta_spec {n : ℕ} (hn : 0 < n) :
    theta n = {d : ℕ | d ∈ A n ∧ Real.sqrt (2*n) < (d : ℝ) ∧
      threshold n ≤ (quotient n d : ℝ) ∧
      (quotient n d : ℝ) < Real.sqrt (2*n)/2 + 1/2}.ncard := by
  unfold theta
  rw [← Set.ncard_coe_finset]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq,mem_coe,mem_fiber hn]
  obtain ⟨hl,hu⟩ := sqrt_bounds n
  obtain ⟨h₁,h₂⟩ := threshold_bounds n
  constructor
  · rintro ⟨hd,ha,hq⟩
    refine ⟨ha,hu.trans_le (by exact_mod_cast hd),?_,quotient_upper hd⟩
    simpa [hq] using h₂
  · rintro ⟨ha,hd,hk,_⟩
    have hd' : cutoff n < d := by exact_mod_cast hl.trans_lt hd
    have hk' : full n < quotient n d := by exact_mod_cast h₁.trans_le hk
    have := large_bound hd'
    have := (full_bounds n).2.2
    exact ⟨hd',ha,by omega⟩

/-- Corrected Theorem 2.6. Moving the divisor count to the left avoids
truncated subtraction. The upper quotient endpoint is (√(2n)+1)/2. -/
theorem theorem_2_6_corrected {n : ℕ} (hn : 0 < n) :
    (A n).ncard + (smallDivisors n (full n)).card =
      ⌊Real.sqrt (2*n)⌋₊ + 2 * full n + theta n ∧ theta n ≤ 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := full_bounds n
  rw [(Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr (sqrt_bounds n)]
  exact ⟨count_at hn h₁ h₂ h₃,fiber_le_two hn _⟩

/-- The literal boundary set on page 10, without the membership condition. -/
def printedBoundary (n : ℕ) : Set ℕ :=
  {d | Real.sqrt (2*n) < (d : ℝ) ∧ threshold n ≤ (quotient n d : ℝ) ∧
      (quotient n d : ℝ) < Real.sqrt (2*n)/2 + 1/2}

theorem printed_counterexample :
    (A 2).ncard = 2 ∧ threshold 2 = 1 ∧ printedBoundary 2 = {3,4} ∧
    ⌊Real.sqrt (2*(2:ℕ))⌋₊ + 2*⌊threshold 2⌋₊ -
      {d : ℕ | d ∣ 2 ∧ (d : ℝ) < threshold 2}.ncard + (printedBoundary 2).ncard = 6 := by
  have hs : Real.sqrt (2*(2:ℕ)) = 2 := by
    convert Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num) using 2; norm_num
  have ht : threshold 2 = 1 := by unfold threshold; rw [hs]; norm_num
  have hb : printedBoundary 2 = {3,4} := by
    ext d
    simp only [printedBoundary,Set.mem_ofPred_eq,hs,ht,Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h₁,h₂,_⟩
      have hd : 2 < d := by exact_mod_cast h₁
      have hk : 1 ≤ quotient 2 d := by exact_mod_cast h₂
      unfold quotient at hk
      have := (Nat.le_div_iff_mul_le (show 0 < d by omega)).mp hk
      omega
    · rintro (rfl|rfl) <;> norm_num [quotient]
  have he : {d : ℕ | d ∣ 2 ∧ (d : ℝ) < threshold 2} = ∅ := by
    rw [ht]
    ext d
    simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
    rintro ⟨hd,hl⟩
    have : d < 1 := by exact_mod_cast hl
    have := Nat.pos_of_dvd_of_pos hd (by decide)
    omega
  refine ⟨?_,ht,hb,?_⟩
  · rw [← coe_obstructions (by decide : 0 < 2),Set.ncard_coe_finset]; decide
  · rw [hs,he,ht,hb]; norm_num

end GaussianWalks
