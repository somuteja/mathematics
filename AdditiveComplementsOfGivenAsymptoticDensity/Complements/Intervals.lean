module

public import Complements.Dilation
public import Complements.Rotation

/-! Uniform distribution for intervals with any endpoint convention, and
the corresponding density for selected integer parts. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Complements

theorem phase_injective {θ : ℝ} (hθ : Irrational θ) : Function.Injective (phase θ) := by
  intro n m he
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp he
  by_contra hne
  have h : (n : ℤ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply (hθ.intCast_mul h).ne_int z
  push_cast
  rw [sub_mul]
  exact hz

private theorem eventually_avoid {θ : ℝ} (hθ : Irrational θ) (a : ℝ) :
    ∀ᶠ n in atTop, phase θ n ≠ a := by
  have hs : (phase θ ⁻¹' {a}).Subsingleton :=
    Set.subsingleton_singleton.preimage (phase_injective hθ)
  obtain ⟨N, hN⟩ := hs.finite.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact fun h => (not_le_of_gt hn) (hN (show n ∈ phase θ ⁻¹' {a} from h))

private theorem count_interval (θ : ℝ) {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    count (phase θ ⁻¹' Set.Ico a b) N = count (window θ b) N - count (window θ a) N := by
  unfold count
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Set.mem_preimage, Set.mem_Ico, window, Set.mem_ofPred_eq]
  grind

/-- Positive indices whose fractional parts land in I. -/
def visits (θ : ℝ) (I : Set ℝ) : Set ℕ := {n | 0 < n ∧ phase θ n ∈ I}

/-- Property (ii). I may include either, both, or neither endpoint. -/
theorem property_ii {θ a b : ℝ} (hθ : Irrational θ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) {I : Set ℝ} (hl : Set.Ioo a b ⊆ I) (hu : I ⊆ Set.Icc a b) :
    HasDensity (visits θ I) (b-a) := by
  have h₁ := density_window hθ ha (hab.trans hb)
  have h₂ := density_window hθ (ha.trans hab) hb
  have hd : HasDensity (phase θ ⁻¹' Set.Ico a b) (b-a) := by
    unfold HasDensity at *
    simpa only [count_interval θ hab, sub_div] using h₂.sub h₁
  apply hd.congr
  filter_upwards [eventually_gt_atTop 0, eventually_avoid hθ a, eventually_avoid hθ b]
    with n hn hn₁ hn₂
  constructor
  · intro h
    exact ⟨hn, hl ⟨lt_of_le_of_ne h.1 (Ne.symm hn₁), h.2⟩⟩
  · intro h
    have hh := hu h.2
    exact ⟨hh.1, lt_of_le_of_ne hh.2 hn₂⟩

/-- Corollary 2.2. The density of the selected integer parts is |I|/θ. -/
theorem corollary_2_2 {θ a b : ℝ} (hθ : Irrational θ) (hp : 1 < θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {I : Set ℝ}
    (hl : Set.Ioo a b ⊆ I) (hu : I ⊆ Set.Icc a b) :
    HasDensity ((fun n : ℕ => ⌊θ * n⌋₊) '' visits θ I) ((b-a)/θ) :=
  (property_ii hθ ha hab hb hl hu).dilate hp.le

end Complements
