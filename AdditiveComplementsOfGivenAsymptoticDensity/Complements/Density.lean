module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Counting positive integers and passing from bounded error to Definition 1.1. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical

namespace Complements

/-- The number of positive members of S up to N, viewed in ℝ. -/
def count (S : Set ℕ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, if i + 1 ∈ S then (1 : ℝ) else 0

theorem count_eq_card (S : Set ℕ) (N : ℕ) :
    count S N = ↑((Icc 1 N).filter (· ∈ S)).card := by
  rw [← sum_boole, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [count, Nat.add_comm]

/-- Definition 1.1. The argument of the limit varies over the reals.
The natural floor also gives the empty count for every x < 1. -/
def HasDensity (S : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun x : ℝ => count S ⌊x⌋₊ / x) atTop (𝓝 d)

@[simp] theorem count_zero (S : Set ℕ) : count S 0 = 0 := by simp [count]

theorem count_succ (S : Set ℕ) (n : ℕ) :
    count S (n + 1) = count S n + if n + 1 ∈ S then 1 else 0 :=
  sum_range_succ _ _

theorem count_mono {S T : Set ℕ} (h : S ⊆ T) (N : ℕ) : count S N ≤ count T N := by
  apply sum_le_sum
  intro i _
  by_cases hi : i + 1 ∈ S
  · simp [hi, h hi]
  · simp [hi]
    split <;> norm_num

theorem count_step (S : Set ℕ) {m n : ℕ} (h : m ≤ n) :
    count S m ≤ count S n ∧ count S n ≤ count S m + (n : ℝ) - m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [count_succ, Nat.cast_add, Nat.cast_one]
    split <;> constructor <;> linarith [ih.1, ih.2]

theorem density_of_bounded_error {S : Set ℕ} {d C : ℝ}
    (h : ∀ n : ℕ, d * n - C ≤ count S n ∧ count S n ≤ d * n + C) :
    HasDensity S d := by
  have h₁ : Tendsto (fun x : ℝ => d * (⌊x⌋₊ / x)) atTop (𝓝 d) := by
    simpa using (tendsto_nat_floor_div_atTop (R := ℝ)).const_mul d
  have h₂ : Tendsto (fun x : ℝ => C / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using h₁.sub h₂)
    (by simpa only [add_zero] using h₁.add h₂)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simpa only [sub_div, mul_div_assoc] using div_le_div_of_nonneg_right (h ⌊x⌋₊).1 hx.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right (h ⌊x⌋₊).2 hx.le

theorem density_empty : HasDensity ∅ 0 := by
  simp [HasDensity, count]

theorem HasDensity.unique {S : Set ℕ} {d e : ℝ} (h : HasDensity S d) (g : HasDensity S e) :
    d = e := tendsto_nhds_unique h g

theorem density_univ : HasDensity Set.univ 1 := by
  simpa [HasDensity, count] using tendsto_nat_floor_div_atTop (R := ℝ)

/-- Squeeze a set between subsets and supersets with densities arbitrarily
close to the target. The approximating sets may depend on the test value. -/
theorem density_of_approx {S : Set ℕ} {d : ℝ}
    (lo : ∀ a < d, ∃ T : Set ℕ, T ⊆ S ∧ ∃ t, HasDensity T t ∧ a < t)
    (hi : ∀ b > d, ∃ T : Set ℕ, S ⊆ T ∧ ∃ t, HasDensity T t ∧ t < b) :
    HasDensity S d := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨T, hT, t, ht, hat⟩ := lo a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp ht).1 _ hat] with x hx h
    exact lt_of_lt_of_le h (div_le_div_of_nonneg_right (count_mono hT _) hx.le)
  · intro b hb
    obtain ⟨T, hT, t, ht, htb⟩ := hi b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp ht).2 _ htb] with x hx h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (count_mono hT _) hx.le) h

/-- Changing finitely many terms preserves density. -/
theorem HasDensity.congr {S T : Set ℕ} {d : ℝ} (h : HasDensity S d)
    (he : ∀ᶠ n in atTop, n ∈ S ↔ n ∈ T) : HasDensity T d := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 he
  have hc (n : ℕ) (hn : m ≤ n) :
      count T n = count S n + (count T m - count S m) := by
    induction n, hn using Nat.le_induction with
    | base => ring
    | succ n hn ih =>
      rw [count_succ, count_succ S, hm _ (by omega), ih]
      ring
  have hz : Tendsto (fun x : ℝ => (count T m - count S m) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold HasDensity at *
  refine (show Tendsto _ _ (𝓝 d) from (add_zero d) ▸ h.add hz).congr' ?_
  filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop m)] with x hx
  rw [hc _ hx, add_div]

end Complements
