module

public import Complements.Density
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-! The powers-of-two examples in Sections 3 and 4. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Complements.Paper

def powers : Set ℕ := Set.range (fun i : ℕ => 2^i)

private def block (n : ℕ) := (range (Nat.log 2 n + 1)).image (fun i => 2^i : ℕ → ℕ)

private theorem truncate_powers (n j : ℕ) {x : ℕ} (hx : x ∈ j • powers) (hle : x ≤ n) :
    x ∈ j • block n := by
  induction j generalizing x with
  | zero =>
    rw [zero_smul, Set.mem_zero] at hx
    rw [zero_smul, Finset.mem_zero]
    exact hx
  | succ j ih =>
    rw [succ_nsmul, Set.mem_add] at hx
    obtain ⟨y, hy, _, ⟨i, rfl⟩, rfl⟩ := hx
    have he : 2^i ≤ n := (Nat.le_add_left _ _).trans hle
    rw [succ_nsmul, Finset.mem_add]
    exact ⟨y, ih hy ((Nat.le_add_right _ _).trans hle), _, mem_image.mpr
      ⟨i, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) he)), rfl⟩, rfl⟩

/-- Any fixed number of powers of two, even with a finite set of shifts,
has density zero. -/
theorem density_powers_add (j : ℕ) {B : Set ℕ} (hf : B.Finite) :
    HasDensity (j • powers + B) 0 := by
  let C := hf.toFinset.card
  have hc (n : ℕ) : count (j • powers + B) n ≤ (↑(Nat.log 2 n + 1) : ℝ)^j * C := by
    have he : (Icc 1 n).filter (· ∈ j • powers + B) ⊆ j • block n + hf.toFinset := by
      intro x hx
      obtain ⟨hx, hx'⟩ := mem_filter.mp hx
      obtain ⟨a, ha, b, hb, e⟩ := Set.mem_add.mp hx'
      exact Finset.mem_add.mpr ⟨a, truncate_powers n j ha
        ((Nat.le_add_right a b).trans (e ▸ (mem_Icc.mp hx).2 : a+b ≤ n)),
        b, hf.mem_toFinset.mpr hb, e⟩
    have hb : (block n).card ≤ Nat.log 2 n + 1 := card_image_le.trans (le_of_eq (card_range _))
    have hu := (card_le_card he).trans (Finset.card_add_le.trans
      (Nat.mul_le_mul_right C (Finset.card_nsmul_le.trans (Nat.pow_le_pow_left hb j))))
    rw [count_eq_card]
    exact_mod_cast hu
  let L := fun x : ℝ => Nat.log 2 ⌊x⌋₊ + 1
  have ht : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (2^n))]
      with x hx
    exact (Nat.le_log_of_pow_le (by decide) hx).trans (Nat.le_succ _)
  have hlim : Tendsto (fun x : ℝ => ((L x : ℝ)^j / 2^(L x)) * (2*C : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_const_div_const_pow_of_one_lt j
      (by norm_num : (1 : ℝ) < 2)).comp ht).mul_const (2*C : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [count_eq_card]
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have he : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x := by
      apply le_trans _ (Nat.floor_le (by linarith : 0 ≤ x))
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hx).ne'
    calc
      _ ≤ ((L x : ℝ)^j * C) / (2 : ℝ)^Nat.log 2 ⌊x⌋₊ :=
        div_le_div₀ (by positivity) (hc _) (by positivity) he
      _ = _ := by
        unfold L
        rw [pow_succ]
        ring

theorem density_powers (j : ℕ) : HasDensity (j • powers) 0 := by
  simpa using density_powers_add j (Set.finite_singleton 0)

end Complements.Paper
