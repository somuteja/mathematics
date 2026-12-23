module

public import Complements.Rotation

/-! Theorem 1.3. The same irrational rotation works for every target density. -/
@[expose] public section
noncomputable section
open Filter
open scoped Pointwise
namespace Complements

theorem phase_add_le (θ : ℝ) (n m : ℕ) :
    phase θ (n+m) ≤ phase θ n + phase θ m := by
  unfold phase
  rw [Nat.cast_add, add_mul]
  exact Int.fract_add_le _ _

theorem phase_sub {θ : ℝ} {m n : ℕ} (hm : m ≤ n) (h : phase θ m ≤ phase θ n) :
    phase θ (n-m) = phase θ n - phase θ m := by
  unfold phase at *
  rw [Nat.cast_sub hm, sub_mul, ← Int.fract_fract_sub_fract]
  exact Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h,
    by linarith [Int.fract_lt_one (n * θ), Int.fract_nonneg (m * θ)]⟩

theorem sumset_upper (θ t : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    j • window θ t ⊆ window θ (j * t) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [succ_nsmul]
    intro n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hn
    change phase θ (a+b) < ↑(j+1) * t
    rw [Nat.cast_succ, add_mul, one_mul]
    exact lt_of_le_of_lt (phase_add_le _ _ _) (add_lt_add (ih ha) hb)

private theorem zero_mem_sumset {A : Set ℕ} (h : 0 ∈ A) (j : ℕ) : 0 ∈ j • A := by
  induction j with
  | zero => rw [zero_smul]; exact Set.mem_zero.mpr rfl
  | succ j ih =>
    rw [succ_nsmul]
    exact Set.mem_add.mpr ⟨0, ih, 0, h, rfl⟩

/-- With δ = {mθ} < t, a phase below jδ can be represented using
copies of m, one remainder and zeros. The size condition makes every
subtraction legal in ℕ. -/
theorem sumset_lower {θ t : ℝ} {m : ℕ} (hm : phase θ m < t) (j : ℕ) :
    window θ (j * phase θ m) ∩ Set.Ici (j*m) ⊆ j • window θ t := by
  induction j with
  | zero =>
    rintro n ⟨hn, _⟩
    change phase θ n < (↑(0 : ℕ) : ℝ) * phase θ m at hn
    simp only [Nat.cast_zero, zero_mul] at hn
    exact (not_lt_of_ge (phase_nonneg θ n) hn).elim
  | succ j ih =>
    rintro n ⟨hn, hsize⟩
    change phase θ n < ↑(j+1) * phase θ m at hn
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    change (j+1)*m ≤ n at hsize
    rw [Nat.succ_mul] at hsize
    rw [succ_nsmul, Set.mem_add]
    by_cases h : phase θ n < phase θ m
    · have hzero : 0 ∈ window θ t := by
        change phase θ 0 < t
        simpa [phase] using (phase_nonneg θ m).trans_lt hm
      exact ⟨0, zero_mem_sumset hzero j, n, h.trans hm, zero_add n⟩
    · refine ⟨n-m, ih ⟨?_, show j*m ≤ n-m by omega⟩, m, hm, by omega⟩
      change phase θ (n-m) < j * phase θ m
      rw [phase_sub (by omega) (le_of_not_gt h)]
      linarith

theorem density_sumset {θ t : ℝ} (hθ : Irrational θ) (ht : 0 ≤ t)
    {j : ℕ} (hj : 1 ≤ j) (hjt : j * t ≤ 1) :
    HasDensity (j • window θ t) (j * t) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have ht' : t ≤ 1 := by
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonneg_right hj₁ ht]
  apply density_of_approx
  · intro a ha
    by_cases h : a < 0
    · exact ⟨∅, Set.empty_subset _, 0, density_empty, h⟩
    obtain ⟨m, hlo, hhi⟩ := phase_between hθ (div_nonneg (le_of_not_gt h) hj'.le)
      ((div_lt_iff₀' hj').mpr ha) ht'
    refine ⟨_, sumset_lower hhi j, j * phase θ m, ?_, (div_lt_iff₀' hj').mp hlo⟩
    apply (density_window hθ (mul_nonneg hj'.le (phase_nonneg θ m))
      ((mul_le_mul_of_nonneg_left hhi.le hj'.le).trans hjt)).congr
    filter_upwards [eventually_ge_atTop (j*m)] with n hn
    exact ⟨fun hx => ⟨hx, hn⟩, fun hx => hx.1⟩
  · intro b hb
    exact ⟨_, sumset_upper θ t hj, _, density_window hθ (mul_nonneg hj'.le ht) hjt, hb⟩

/-- Theorem 1.3, simultaneously for all orders, including both endpoints. -/
theorem theorem_1_3 {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Set ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ k → HasDensity (j • A) (j * α / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨window (Real.sqrt 2) (α / k), fun j hj hjk => ?_⟩
  rw [mul_div_assoc]
  apply density_sumset irrational_sqrt_two (div_nonneg h₀ hk'.le) hj
  rw [← mul_div_assoc, div_le_iff₀ hk', one_mul]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg j) h₁).trans (by exact_mod_cast hjk)

theorem prescribed_order {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Set ℕ, HasDensity (k • A) α := by
  obtain ⟨A, hA⟩ := theorem_1_3 h₀ h₁ hk
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact ⟨A, by simpa [mul_div_cancel_left₀ _ hn] using hA k (by omega) le_rfl⟩

/-- The original self-complement question, written with pointwise addition. -/
theorem self_complement {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    ∃ A : Set ℕ, HasDensity (A + A) α := by
  obtain ⟨A, h⟩ := prescribed_order h₀ h₁ (k := 2) le_rfl
  exact ⟨A, by simpa only [two_nsmul] using h⟩

end Complements
