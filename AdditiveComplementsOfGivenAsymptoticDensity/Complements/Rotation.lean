module

public import Complements.Density
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! Irrational rotation. First count intervals ending at orbit points by
telescoping, then approximate arbitrary endpoints from both sides. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical

namespace Complements

def phase (θ : ℝ) (n : ℕ) : ℝ := Int.fract (n * θ)

def window (θ t : ℝ) : Set ℕ := {n | phase θ n < t}

theorem phase_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ phase θ n := Int.fract_nonneg _
theorem phase_lt_one (θ : ℝ) (n : ℕ) : phase θ n < 1 := Int.fract_lt_one _

theorem phase_between {θ : ℝ} (hθ : Irrational θ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ m : ℕ, a < phase θ m ∧ phase θ m < b := by
  have hd : DenseRange (fun n : ℕ => n • (θ : AddCircle (1 : ℝ))) := by
    rw [denseRange_iff_closure_range, ← closure_range_zsmul_eq_nsmul (θ : AddCircle (1 : ℝ)),
      ← denseRange_iff_closure_range, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact hθ
  let q : ℝ → AddCircle (1 : ℝ) := fun x => x
  have ho : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  obtain ⟨m, x, hx, he⟩ := hd.exists_mem_open (ho _ isOpen_Ioo)
    ((Set.nonempty_Ioo.mpr hab).image q)
  have hx' : x ∈ Set.Ico 0 (0 + (1 : ℝ)) :=
    ⟨ha.trans hx.1.le, by simpa using hx.2.trans_le hb⟩
  have hm : phase θ m ∈ Set.Ico 0 (0 + (1 : ℝ)) :=
    ⟨phase_nonneg _ _, by simpa using phase_lt_one θ m⟩
  have he' : x = phase θ m := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hx' hm).mp
    rw [phase, AddCircle.coe_fract, ← nsmul_eq_mul, AddCircle.coe_nsmul]
    exact he
  exact ⟨m, he' ▸ hx⟩

private theorem crossing (x y : ℝ) :
    (if Int.fract x < Int.fract y then (1 : ℝ) else 0) =
      Int.fract y + (Int.fract (x - y) - Int.fract x) := by
  rw [← Int.fract_fract_sub_fract]
  split
  · rename_i h
    have e := (Int.fract_eq_self (a := Int.fract x - Int.fract y + 1)).mpr
      ⟨by linarith [Int.fract_nonneg x, Int.fract_lt_one y], by linarith⟩
    rw [Int.fract_add_one] at e
    linarith
  · rename_i h
    rw [(Int.fract_eq_self (a := Int.fract x - Int.fract y)).mpr ⟨by linarith,
      by linarith [Int.fract_lt_one x, Int.fract_nonneg y]⟩]
    ring

private theorem block_bounds (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i < 1) (n m : ℕ) :
    0 ≤ ∑ i ∈ range m, f (n + i) ∧ ∑ i ∈ range m, f (n + i) ≤ (m : ℝ) := by
  refine ⟨sum_nonneg fun i _ => (hf _).1, ?_⟩
  calc
    _ ≤ ∑ _i ∈ range m, (1 : ℝ) := sum_le_sum fun i _ => (hf _).2.le
    _ = _ := by simp

/-- For a threshold {mθ}, the discrepancy is a difference of two sums
of m fractional parts. This identity does not require irrationality. -/
theorem density_at_phase (θ : ℝ) (m : ℕ) :
    HasDensity (window θ (phase θ m)) (phase θ m) := by
  apply density_of_bounded_error (C := m)
  intro n
  let f : ℕ → ℝ := fun i => Int.fract ((↑(i+1) : ℝ) * θ - m * θ)
  have hf (i : ℕ) : 0 ≤ f i ∧ f i < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have he : count (window θ (phase θ m)) n =
      phase θ m * n + ((∑ i ∈ range n, f i) - ∑ i ∈ range n, f (m+i)) := by
    calc
      _ = ∑ i ∈ range n, (phase θ m + (f i - f (m+i))) := by
        refine sum_congr rfl fun i _ => ?_
        have e : f (m+i) = phase θ (i+1) := by
          unfold f phase
          congr 1
          push_cast
          ring
        rw [e]
        exact crossing (↑(i+1) * θ) (m * θ)
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
                      mul_comm (n : ℝ)]
  have ht := sum_range_add f n m
  rw [Nat.add_comm n m, sum_range_add] at ht
  have h₁ := block_bounds f hf n m
  have h₂ := block_bounds f hf 0 m
  simp only [zero_add] at h₂
  rw [he]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Property (ii) for initial intervals. Membership of zero does not
affect the count in Definition 1.1. -/
theorem density_window {θ t : ℝ} (hθ : Irrational θ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    HasDensity (window θ t) t := by
  apply density_of_approx
  · intro a ha
    by_cases h : a < 0
    · exact ⟨∅, Set.empty_subset _, 0, density_empty, h⟩
    obtain ⟨m, hm, hm'⟩ := phase_between hθ (le_of_not_gt h) ha ht'
    exact ⟨_, fun _ hx => lt_trans hx hm', _, density_at_phase θ m, hm⟩
  · intro b hb
    by_cases h : 1 < b
    · exact ⟨Set.univ, Set.subset_univ _, 1, density_univ, h⟩
    obtain ⟨m, hm, hm'⟩ := phase_between hθ ht hb (le_of_not_gt h)
    exact ⟨_, fun _ hx => lt_trans hx hm, _, density_at_phase θ m, hm'⟩

end Complements
