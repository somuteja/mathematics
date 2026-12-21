module
public import Gaps.Rows
public import Mathlib.NumberTheory.ZetaValues

/-! Corollaries 1–3, 5, 7 and 8. -/
@[expose] public section
noncomputable section
open Filter Topology Finset Real
namespace Gaps

lemma split {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (n : ℕ) :
    row k s n = row (2*k) s n + row (2*k) s (n+k) := by
  apply (row_sum hk hs n).unique
  apply HasSum.even_add_odd
  · exact (row_sum (by omega : 0 < 2*k) hs n).congr_fun fun m => by congr 1; ring
  · exact (row_sum (by omega : 0 < 2*k) hs (n+k)).congr_fun fun m => by congr 1; ring

lemma last_row {k : ℕ} (hk : 0 < k) (s : ℕ) :
    row k s (k-1) = zeta s / (k : ℝ)^s := by
  unfold row zeta
  rw [← tsum_div_const]
  refine tsum_congr fun m => ?_
  simp only [term, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
  rw [show (k : ℝ)-1+k*m+1 = (m+1)*k by ring, mul_pow]
  field_simp

lemma two {s : ℕ} (hs : 2 ≤ s) : row 2 s 0 + row 2 s 1 = zeta s := by
  simpa [row, zeta] using (split (k := 1) (by decide) hs 0).symm

lemma four {s : ℕ} (hs : 2 ≤ s) :
    row 4 s 0 + row 4 s 2 = row 2 s 0 ∧ row 4 s 1 + row 4 s 3 = row 2 s 1 :=
  ⟨(split (k := 2) (by decide) hs 0).symm, (split (k := 2) (by decide) hs 1).symm⟩

lemma eta_value {s : ℕ} (hs : 2 ≤ s) : eta s = zeta s - 2 * (zeta s / 2^s) := by
  have h : HasSum (fun n => (-1 : ℝ)^n * term s n) (row 2 s 0 + -row 2 s 1) := by
    apply HasSum.even_add_odd
    · exact (row_sum (k := 2) (by decide) hs 0).congr_fun fun n => by simp [pow_mul]
    · exact (row_sum (k := 2) (by decide) hs 1).neg.congr_fun fun n => by
        rw [pow_succ, pow_mul, Nat.add_comm 1]; norm_num
  rw [tendsto_nhds_unique (eta_sum (by omega : 1 ≤ s)) h.tendsto_sum_nat]
  have he : row 2 s 1 = zeta s / 2^s := by simpa using last_row (k := 2) (by decide) s
  linarith [two hs]

theorem corollary_1 {s : ℕ} (hs : 3 ≤ s) :
    HasSum (row 2 s) ((zeta (s-1) + (2^s-1) * zeta s / 2^s) / 2) := by
  convert plain (by decide : 0 < 2) hs using 1
  norm_num [sum_range_succ]
  have he : row 2 s 1 = zeta s / 2^s := by simpa using last_row (k := 2) (by decide) s
  rw [show ((2 : ℝ)^s-1) * zeta s / 2^s = zeta s - zeta s / 2^s by field_simp]
  linarith [two (by omega : 2 ≤ s)]

theorem corollary_2 {s : ℕ} (hs : 2 ≤ s) :
    OrderedSum (fun n => (-1)^n * row 2 s n)
      ((eta s + eta (s-1) + zeta s / 2^s) / 2) := by
  convert weighted (by decide : 0 < 2) hs (by simp) (by norm_num)
    (by norm_num [sum_range_succ]) (eta_sum (by omega)) (eta_sum (by omega)) using 1
  norm_num [sum_range_succ, eta_value hs]
  have he : row 2 s 1 = zeta s / 2^s := by simpa using last_row (k := 2) (by decide) s
  linarith [two hs]

theorem corollary_3 {s : ℕ} (hs : 3 ≤ s) :
    HasSum (row 4 s) ((1 - 1/4^s) * zeta s / 2 + (zeta (s-1) + beta s)/4) := by
  convert plain (by decide : 0 < 4) hs using 1
  norm_num [sum_range_succ, beta]
  have he : row 4 s 3 = zeta s / 4^s := by simpa using last_row (k := 4) (by decide) s
  have hs' : 2 ≤ s := by omega
  rw [div_eq_mul_inv (zeta s)] at he
  linarith [two hs', (four hs').1, (four hs').2]

theorem corollary_5 {s : ℕ} (hs : 2 ≤ s) :
    OrderedSum (fun n => (-1)^n * row 4 s n)
      (((1 + 1/4^s)/2 - 1/2^s) * zeta s + (eta (s-1) + beta s)/4) := by
  convert weighted (by decide : 0 < 4) hs (by simp) (by norm_num)
    (by norm_num [sum_range_succ]) (eta_sum (by omega)) (eta_sum (by omega)) using 1
  norm_num [sum_range_succ, eta_value hs, beta]
  have he : row 4 s 3 = zeta s / 4^s := by simpa using last_row (k := 4) (by decide) s
  have hf : row 2 s 1 = zeta s / 2^s := by simpa using last_row (k := 2) (by decide) s
  simp only [div_eq_mul_inv (zeta s)] at he hf ⊢
  linarith [two hs, (four hs).1, (four hs).2]

/-- Positive-order polygamma on the positive real axis, by its Hurwitz series. -/
def polygamma (r : ℕ) (a : ℝ) : ℝ :=
  (-1)^(r+1) * r.factorial * ∑' m : ℕ, 1 / (m+a)^(r+1)

lemma psi_row {s k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (j : ℕ) :
    polygamma (s-1) ((j+1 : ℝ)/k) =
      (-1)^s * (s-1).factorial * ((k : ℝ)^s * row k s j) := by
  unfold polygamma row
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [term, Nat.cast_add, Nat.cast_mul]
  rw [show (m : ℝ)+(j+1)/k = (j+k*m+1)/k by field_simp; ring, div_pow]
  simp [div_eq_mul_inv]

theorem corollary_7 {s k : ℕ} (hk : 0 < k) (hs : 3 ≤ s) :
    HasSum (row k s) (zeta s + zeta (s-1)/k +
      (-1)^(s+1) / ((k : ℝ)^(s+1) * (s-1).factorial) *
        ∑ j ∈ range k, (j+1 : ℝ) * polygamma (s-1) ((j+1 : ℝ)/k)) := by
  convert plain hk hs using 1
  rw [sub_eq_add_neg, div_eq_mul_inv (∑ j ∈ range k, _), sum_mul, ← sum_neg_distrib, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [psi_row hk (by omega), pow_succ, pow_succ]
  have hf := Nat.factorial_pos (s-1)
  have he : (-1 : ℝ)^s * (-1)^s = 1 := by rw [← mul_pow]; norm_num
  field_simp
  grind

lemma zeta_eq {s : ℕ} (hs : 2 ≤ s) : zeta s = ∑' n : ℕ, 1 / (n : ℝ)^s := by
  rw [(Real.summable_one_div_nat_pow.mpr hs).tsum_eq_zero_add]
  simp [zeta, term, zero_pow (by omega : s ≠ 0)]

lemma zeta_two : zeta 2 = π^2/6 := (zeta_eq (by decide)).trans hasSum_zeta_two.tsum_eq

theorem corollary_8 {k : ℕ} (hk : 0 < k) :
    HasSum (row k 3) (zeta 3 + π^2/(6*k) + 1/(2*(k : ℝ)^4) *
      ∑ j ∈ range k, (j+1 : ℝ) * polygamma 2 ((j+1 : ℝ)/k)) := by
  convert corollary_7 hk (by decide : 3 ≤ 3) using 1
  norm_num [Nat.factorial, zeta_two]
  ring

theorem cubic_two : HasSum (row 2 3) (π^2/12 + 7/16*zeta 3) := by
  convert corollary_1 (by decide : 3 ≤ 3) using 1
  norm_num [zeta_two]
  ring

end Gaps
