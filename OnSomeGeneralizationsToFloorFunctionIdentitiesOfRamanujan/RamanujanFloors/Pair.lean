module

public import RamanujanFloors.Roots

/-! Section 4.1. The two-root estimates and the unconditional range. -/
@[expose] public section
namespace RamanujanFloors

private theorem double_radical {k : ℕ} (hk : 0 < k) (n : ℝ) :
    (2 : ℝ)^k*n + 2^(k-1) = 2^k*(n+1/2) := by
  rw [scaled_mean hk (by norm_num : (0 : ℝ) < 2)]
  conv => lhs; lhs; lhs; rw [← Nat.sub_add_cancel hk, pow_succ]
  ring

theorem double_root {k : ℕ} (hk : 0 < k) {n : ℝ} (hn : 0 ≤ n) :
    root k (2^k*n + 2^(k-1)) = 2*root k (n + 1/2) := by
  rw [double_radical hk, root_scale hk (by norm_num) (by positivity)]

/-- Lemma 8. -/
theorem lemma8 (n : ℕ) {k : ℕ} (hk : 1 < k) :
    ⌊root k ((2 : ℝ)^k*n + 2^(k-1) - 1)⌋ = ⌊root k ((2 : ℝ)^k*n + 2^(k-1))⌋ := by
  have hk' : 0 < k := by omega
  have h : ¬ (2 : ℕ)^k ∣ 2 :=
    fun hd => (show (2 : ℕ)^1 < 2^k from pow_lt_pow_right₀ (by decide) hk).not_ge
      (by simpa using Nat.le_of_dvd (by decide : 0 < 2) hd)
  have e := predecessor hk' (A := 2^(k-1)*(2*n+1)) (by positivity)
    (not_power (by decide) hk' Nat.prime_two dvd_rfl h (by omega))
  push_cast at e
  rw [double_radical hk', scaled_mean hk' (by norm_num : (0 : ℝ) < 2)]
  exact e

/-- A squared AM-GM comparison used twice, including in the small-n case. -/
theorem pair_lower {k : ℕ} (hk : 0 < k) {n t : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t)
    (h : t^2 ≤ n*(n+1)) : 2*root k t < root k n + root k (n+1) := by
  have he : root k t ^ 2 ≤ root k n * root k (n+1) := by
    apply le_of_pow_le_pow_left₀ hk.ne'
      (mul_nonneg (root_nonneg _ hn) (root_nonneg _ (by positivity)))
    rw [← pow_mul, mul_comm 2 k, pow_mul, mul_pow, root_pow hk ht, root_pow hk hn,
      root_pow hk (by positivity)]
    exact h
  have hd := root_strict hk hn (show n < n+1 by linarith)
  apply lt_of_pow_lt_pow_left₀ 2
    (add_nonneg (root_nonneg _ hn) (root_nonneg _ (by positivity)))
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hd.ne)]

/-- Lemma 9. Writing the threshold as 2^k ≤ 8n also handles k = 2. -/
theorem lemma9 {n k : ℕ} (hk : 1 < k) (h : 2^k ≤ 8*n) :
    root k ((2 : ℝ)^k*n + 2^(k-1) - 1) < root k n + root k (n+1) := by
  have hk' : 0 < k := by omega
  have hb : 2 ≤ (2 : ℝ)^k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k by omega)
  have hn : (2 : ℝ)^k ≤ 8*n := by exact_mod_cast h
  let t : ℝ := n + 1/2 - 1/2^k
  have hsmall : (1 : ℝ)/2^k ≤ 1/2 := by gcongr
  have ht : 0 ≤ t := by unfold t; linarith [Nat.cast_nonneg (α := ℝ) n]
  have e : (2 : ℝ)^k*n + 2^(k-1) - 1 = 2^k*t := by
    rw [double_radical hk']
    unfold t
    field_simp
  rw [e, root_scale hk' (by norm_num) ht]
  apply pair_lower hk' (by positivity) ht
  have aux : (1 : ℝ)/4 ≤ 2*n*(1/2^k) := by
    field_simp
    linarith
  unfold t
  nlinarith [show (0 : ℝ) < 1/2^k by positivity]

/-- Lemma 10, by strict concavity of the kth root. -/
theorem lemma10 (n : ℕ) {k : ℕ} (hk : 1 < k) :
    root k n + root k (n+1) < root k ((2 : ℝ)^k*n + 2^(k-1)) := by
  rw [double_root (by omega) (by positivity)]
  have hc := Real.strictConcaveOn_rpow (p := (k : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hk))
  have e := hc.2 (show (n : ℝ) ∈ Set.Ici (0 : ℝ) from Nat.cast_nonneg _)
    (show (n : ℝ)+1 ∈ Set.Ici (0 : ℝ) from by exact add_nonneg (Nat.cast_nonneg _) zero_le_one)
    (by linarith) (show (0 : ℝ) < 1/2 by norm_num) (show (0 : ℝ) < 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, show (1 : ℝ)/2*n + 1/2*(n+1) = n+1/2 by ring] at e
  unfold root
  linarith

theorem theorem2_large {n k : ℕ} (hk : 1 < k) (h : 2^k ≤ 8*n) :
    ⌊root k n + root k (n+1)⌋ = ⌊2*root k (n + 1/2)⌋ := by
  rw [← double_root (by omega) (by positivity)]
  refine le_antisymm (Int.floor_mono (lemma10 n hk).le) ?_
  rw [← lemma8 n hk]
  exact Int.floor_mono (lemma9 hk h).le

/-- Equation (3). The bound in Lemma 9 includes n = 2. -/
theorem ramanujan3 (n : ℕ) (hn : 0 < n) :
    ⌊Real.sqrt n + Real.sqrt (n+1)⌋ = ⌊Real.sqrt (4*n+2)⌋ := by
  have h := theorem2_large (n := n) (k := 2) (by decide) (by norm_num; omega)
  rw [← double_root (by decide) (by positivity)] at h
  norm_num [root_two] at h
  exact h

end RamanujanFloors
