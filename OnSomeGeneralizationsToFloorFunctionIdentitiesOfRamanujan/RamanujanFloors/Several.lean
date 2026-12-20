module

public import RamanujanFloors.Means

/-! Theorem 3. The threshold is expressed without division in ℕ. -/
@[expose] public section
namespace RamanujanFloors
open Finset

private theorem shifted_pos {l n k : ℕ} (hl : 0 < l) (hn : 0 < n)
    {s : ℝ} (hs : 0 < s) : 0 < (n : ℝ) + s/l - 1/(l : ℝ)^k := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (1 : ℝ)/(l : ℝ)^k ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ hl'
  linarith [show 0 < s/l by positivity]

/-- Equation (11). The factor n appears on both sides of the consecutive-integer
comparison, as required by the algebra in the last display (13). -/
theorem mean_floor {l n s k p : ℕ} (hl : 0 < l) (hn : 0 < n) (hk : 0 < k)
    (hp : p.Prime) (hd : p ∣ l) (hnd : ¬ p^k ∣ l) (hs : ¬ p ∣ s) :
    ⌊(l : ℝ)*root k (n + (s : ℝ)/l - 1/(l : ℝ)^k)⌋ =
    ⌊(l : ℝ)*root k (n + (s : ℝ)/l)⌋ := by
  have hs' : 0 < s := Nat.pos_of_ne_zero fun e => hs (e ▸ dvd_zero _)
  have ht : ¬ p ∣ l*n+s := mt (Nat.dvd_add_right (dvd_mul_of_dvd_left hd n)).mp hs
  have h := predecessor hk (A := l^(k-1)*(l*n+s)) (by positivity)
    (not_power hl hk hp hd hnd ht)
  push_cast at h
  rw [← scaled_mean hk (by positivity : (0 : ℝ) < l)] at h
  rw [← root_scale hk (by positivity) (shifted_pos (k := k) hl hn (by positivity : (0 : ℝ) < s)).le,
      ← root_scale hk (by positivity) (by positivity), mul_sub,
      mul_one_div_cancel (by positivity : (l : ℝ)^k ≠ 0)]
  exact h

/-- Theorem 3, also allowing some zero shifts. The prime condition ensures
that their sum is positive. -/
theorem theorem3 {l n k p : ℕ} (x : Fin l → ℕ) (hl : 0 < l) (hn : 0 < n) (hk : 0 < k)
    (hp : p.Prime) (hd : p ∣ l) (hnd : ¬ p^k ∣ l) (hs : ¬ p ∣ ∑ i, x i)
    (bound : l^(k-1) * (∑ i, x i ^ 2) ≤ 2*n) :
    ⌊∑ i, root k ((n : ℝ) + x i)⌋ = ⌊(l : ℝ)*root k (n + (∑ i, (x i : ℝ))/l)⌋ := by
  have hx (i : Fin l) : 0 ≤ (x i : ℝ) := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  have hsum : 0 < ∑ i, x i := Nat.pos_of_ne_zero fun e => hs (e ▸ dvd_zero _)
  have hq := shifted_pos (k := k) hl hn (s := ∑ i, (x i : ℝ)) (by exact_mod_cast hsum)
  refine le_antisymm (Int.floor_mono (mean_upper hl hk hn'.le hx)) ?_
  have he := mean_floor hl hn hk hp hd hnd hs
  rw [Nat.cast_sum] at he
  rw [← he]
  exact Int.floor_mono ((product_lower hl hk hn' hx (by exact_mod_cast bound) hq).trans
    (mean_lower hl hk hn'.le hx))

end RamanujanFloors
