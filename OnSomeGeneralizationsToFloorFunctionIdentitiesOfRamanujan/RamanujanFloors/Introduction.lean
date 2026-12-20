module

public import RamanujanFloors.Inverse
public import RamanujanFloors.Pair

/-! The two chains of equalities attributed to Chen in the introduction. -/
@[expose] public section
namespace RamanujanFloors
open Real

theorem chen_shifts (n : ℕ) :
    ⌊1/2 + √((n : ℝ) + 1/4)⌋ = ⌊1/2 + √((n : ℝ) + 1/2)⌋ ∧
    ⌊1/2 + √((n : ℝ) + 1/2)⌋ = ⌊1/2 + √((n : ℝ) + 3/4)⌋ := by
  refine ⟨(ramanujan2 n).symm, (ramanujan2 n).trans ?_⟩
  have h := corollary6 2 1 n 3 (by decide) (by decide) (by decide)
  push_cast at h
  rw [show 4*(n : ℝ)+3 = 4*(n+3/4 : ℝ) by ring,
      show 4*(n : ℝ)+1 = 4*(n+1/4 : ℝ) by ring,
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √4 = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]] at h
  convert h using 2 <;> ring

theorem chen_sums (n : ℕ) (hn : 0 < n) :
    ⌊√(n : ℝ) + √(n+1)⌋ = ⌊√(n : ℝ) + √(n+2)⌋ ∧
    ⌊√(n : ℝ) + √(n+2)⌋ = ⌊√(4*n+1)⌋ ∧
    ⌊√(4*(n : ℝ)+1)⌋ = ⌊√(4*n+2)⌋ ∧
    ⌊√(4*(n : ℝ)+2)⌋ = ⌊√(4*n+3)⌋ := by
  have he (j : ℕ) (h : 1 ≤ j) (h' : j ≤ 3) :
      ⌊√(4*(n : ℝ)+1)⌋ = ⌊√(4*n+j)⌋ := by
    simpa using corollary6 1 0 n j (by decide) h h'
  have h2 := he 2 (by decide) (by decide)
  have h3 := he 3 (by decide) (by decide)
  push_cast at h2 h3
  have hl := (ramanujan3 n hn).trans h2.symm
  have hsum : ⌊√(n : ℝ) + √(n+2)⌋ ≤ ⌊√(4*(n : ℝ)+3)⌋ := by
    let z := ⌊√(n : ℝ) + √(n+2)⌋
    have hz : (0 : ℝ) ≤ z := by
      have hz0 : 0 ≤ z := Int.floor_nonneg.mpr (by positivity)
      exact_mod_cast hz0
    have ha := pow_le_pow_left₀ hz (Int.floor_le _) 2
    have hd := sqrt_lt_sqrt (Nat.cast_nonneg (α := ℝ) n) (show (n : ℝ) < n+2 by linarith)
    have hb : (z : ℝ)^2 < 4*n+4 := by
      nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
        sq_sqrt (by positivity : (0 : ℝ) ≤ n+2), sq_pos_of_ne_zero (sub_ne_zero.mpr hd.ne)]
    have hc : z^2 < (4 : ℤ)*n+4 := by exact_mod_cast hb
    apply Int.le_floor.mpr
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    change (z : ℝ)^2 ≤ 4*n+3
    exact_mod_cast (show z^2 ≤ 4*(n : ℤ)+3 by omega)
  have hs : ⌊√(n : ℝ) + √(n+1)⌋ = ⌊√(n : ℝ) + √(n+2)⌋ := by
    refine le_antisymm (Int.floor_mono (by gcongr; norm_num)) ?_
    rw [hl, h3]
    exact hsum
  exact ⟨hs, hs.symm.trans hl, h2, h2.symm.trans h3⟩

end RamanujanFloors
