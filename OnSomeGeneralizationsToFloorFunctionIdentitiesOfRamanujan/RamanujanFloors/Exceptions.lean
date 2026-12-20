module

public import RamanujanFloors.Pair

/-! Section 4.1. Localization of the exceptions and equation (6). -/
@[expose] public section
namespace RamanujanFloors

def Exceptional (n k : ℕ) : Prop :=
  0 < n ∧ 1 < k ∧ ⌊root k n + root k (n+1)⌋ ≠ ⌊2*root k (n + 1/2)⌋

theorem exceptional_floors {n k : ℕ} (h : Exceptional n k) :
    ⌊root k n + root k (n+1)⌋ = 2 ∧ ⌊2*root k (n+1/2)⌋ = 3 := by
  obtain ⟨hn,hk,he⟩ := h
  have hk' : 0 < k := by omega
  have small : 8*n < 2^k := lt_of_not_ge (mt (theorem2_large hk) he)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ root k n := by
    simpa [root] using root_mono k zero_le_one hn'
  have h2 := root_mono k (Nat.cast_nonneg (α := ℝ) n) (show (n : ℝ) ≤ n+1 by linarith)
  have lo : 2 ≤ ⌊root k n + root k (n+1)⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have sm : 8*(n : ℝ) < 2^k := by exact_mod_cast small
  have up : root k ((n : ℝ)+1/2) < 2 := by
    apply lt_of_pow_lt_pow_left₀ k (by norm_num)
    rw [root_pow hk' (by positivity)]
    linarith
  have hi : ⌊2*root k (n+1/2)⌋ < 4 := Int.floor_lt.mpr (by push_cast; linarith)
  have hu := lemma10 n hk
  rw [double_root hk' (by positivity)] at hu
  have := Int.floor_mono hu.le
  omega

/-- A possible exception lies immediately to the left of (3/2)^k.
The second inequality uses the geometric mean. -/
theorem exceptional_bounds {n k : ℕ} (h : Exceptional n k) :
    (3/2 : ℝ)^k ≤ n+1/2 ∧ (n : ℝ)*(n+1) < ((3/2 : ℝ)^k)^2 := by
  obtain ⟨a,b⟩ := exceptional_floors h
  have hk : 0 < k := by have := h.2.1; omega
  have hu := (Int.floor_eq_iff.mp a).2
  have hl := (Int.floor_eq_iff.mp b).1
  push_cast at hu hl
  constructor
  · have hx : (3/2 : ℝ) ≤ root k ((n : ℝ)+1/2) := by linarith
    simpa only [root_pow hk (by positivity : (0 : ℝ) ≤ n+1/2)] using
      pow_le_pow_left₀ (by norm_num) hx k
  · by_contra! he
    have hx := pair_lower hk (Nat.cast_nonneg (α := ℝ) n) (by positivity) he
    rw [show root k ((3/2 : ℝ)^k) = 3/2 from
      Real.pow_rpow_inv_natCast (by norm_num) hk.ne'] at hx
    linarith

theorem exception_form {n k : ℕ} (h : Exceptional n k) : (n : ℤ) = ⌊(3/2 : ℝ)^k⌋ := by
  obtain ⟨lo,hi⟩ := exceptional_bounds h
  symm
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor
  · exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith)).le
  · linarith

/-- Equation (6) in a one-sided form with cleared denominator. -/
theorem exception_close {n k : ℕ} (h : Exceptional n k) :
    0 ≤ (2*(n : ℝ)+1) - 2*(3/2 : ℝ)^k ∧
    ((2*(n : ℝ)+1) - 2*(3/2 : ℝ)^k) * (4*(3/2 : ℝ)^k) < 1 := by
  obtain ⟨lo,hi⟩ := exceptional_bounds h
  constructor
  · linarith
  · nlinarith [sq_nonneg (2*(n : ℝ)+1 - 2*(3/2 : ℝ)^k)]

end RamanujanFloors
