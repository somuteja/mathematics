module

public import Complements.Paper.Beatty
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! Lemma 2.3. Count visits before applying the strictly increasing floor map. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Complements Complements.Paper
open scoped Classical
namespace SumsetsII

def selected (θ : ℝ) (I : Set ℝ) := term θ '' visits θ I

/-- Inclusion-exclusion for the positive-index counting convention. -/
private theorem density_union {S T : Set ℕ} {a b c : ℝ}
    (hs : HasDensity S a) (ht : HasDensity T b) (hi : HasDensity (S ∩ T) c) :
    HasDensity (S ∪ T) (a+b-c) := by
  have eq (n : ℕ) : count (S ∪ T) n = count S n + count T n - count (S ∩ T) n := by
    unfold count
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i+1 ∈ S <;> by_cases g : i+1 ∈ T <;> simp [h,g]
  unfold HasDensity at *
  simpa only [eq, sub_div, add_div] using (hs.add ht).sub hi

private theorem visit_interval {θ a b : ℝ} (hi : Irrational θ)
    (h : Ioo a b ⊆ Icc (0:ℝ) 1) :
    HasDensity (visits θ (Ioo a b)) (volume.real (Ioo a b)) := by
  by_cases hab : a < b
  · have hc := closure_minimal h isClosed_Icc
    rw [closure_Ioo hab.ne] at hc
    rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab.le)]
    exact property_ii hi (hc (left_mem_Icc.mpr hab.le)).1 hab.le
      (hc (right_mem_Icc.mpr hab.le)).2 Subset.rfl Ioo_subset_Icc_self
  rw [Ioo_eq_empty hab]
  simpa [visits] using density_empty

theorem uniform_intervals {θ : ℝ} (hi : Irrational θ) {ι : Type*}
    (s : Finset ι) (l r : ι → ℝ)
    (h : (⋃ i ∈ s, Ioo (l i) (r i)) ⊆ Icc (0:ℝ) 1) :
    HasDensity (visits θ (⋃ i ∈ s, Ioo (l i) (r i)))
      (volume.real (⋃ i ∈ s, Ioo (l i) (r i))) := by
  induction s using Finset.induction_on generalizing l r with
  | empty => simpa [visits] using density_empty
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert] at h ⊢
    let I := Ioo (l i) (r i)
    let J := ⋃ j ∈ s, Ioo (l j) (r j)
    have hI : I ⊆ Icc (0:ℝ) 1 := subset_union_left.trans h
    have hJ : J ⊆ Icc (0:ℝ) 1 := subset_union_right.trans h
    have hIJ : HasDensity (visits θ (I ∩ J)) (volume.real (I ∩ J)) := by
      have sub : I ∩ J ⊆ Icc (0:ℝ) 1 := inter_subset_left.trans hI
      simp only [I,J,inter_iUnion₂,Ioo_inter_Ioo] at sub ⊢
      exact ih _ _ sub
    have eq : volume.real (I ∪ J) = volume.real I + volume.real J - volume.real (I ∩ J) :=
      eq_sub_of_add_eq (measureReal_union_add_inter' measurableSet_Ioo
        (measure_ne_top_of_subset hI measure_Icc_lt_top.ne)
        (measure_ne_top_of_subset hJ measure_Icc_lt_top.ne))
    rw [eq,show visits θ (I ∪ J) = visits θ I ∪ visits θ J by ext; simp [visits,and_or_left]]
    apply density_union (visit_interval hi hI) (ih l r hJ)
    rwa [show visits θ I ∩ visits θ J = visits θ (I ∩ J) by ext; simp [visits]; tauto]

/-- Lemma 2.3, including overlapping intervals and the empty union. -/
theorem lemma_2_3 {θ : ℝ} (hi : Irrational θ) (hp : 1 < θ)
    {ι : Type*} (s : Finset ι) (l r : ι → ℝ)
    (h : (⋃ i ∈ s, Ioo (l i) (r i)) ⊆ Icc (0:ℝ) 1) :
    HasDensity (selected θ (⋃ i ∈ s, Ioo (l i) (r i)))
      (volume.real (⋃ i ∈ s, Ioo (l i) (r i)) / θ) :=
  (uniform_intervals hi s l r h).dilate hp.le

end SumsetsII
