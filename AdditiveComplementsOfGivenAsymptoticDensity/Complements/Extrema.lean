module

public import Complements.Density

/-! Lower and upper densities, and computation by enumeration (Lemma 2.1). -/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical

namespace Complements

def ratio (S : Set ℕ) (x : ℝ) : ℝ := count S ⌊x⌋₊ / x
def lowerDensity (S : Set ℕ) : ℝ := liminf (ratio S) atTop
def upperDensity (S : Set ℕ) : ℝ := limsup (ratio S) atTop

def BoundedRatio {ι : Type} [Preorder ι] (f : ι → ℝ) : Prop :=
  IsBoundedUnder (· ≥ ·) atTop f ∧ IsBoundedUnder (· ≤ ·) atTop f

theorem bounded_ratio (S : Set ℕ) : BoundedRatio (ratio S) := by
  have h : ∀ᶠ x in atTop, 0 ≤ ratio S x ∧ ratio S x ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hc := count_step S (Nat.zero_le ⌊x⌋₊)
    simp only [count_zero, Nat.cast_zero, zero_add, sub_zero] at hc
    exact ⟨div_nonneg hc.1 hx.le, (div_le_one hx).mpr (hc.2.trans (Nat.floor_le hx.le))⟩
  exact ⟨isBoundedUnder_of_eventually_ge (h.mono fun _ he => he.1),
    isBoundedUnder_of_eventually_le (h.mono fun _ he => he.2)⟩

/-- Compare the extreme limits by bracketing each late value of c f
between two late values of d g, up to an arbitrarily small error. -/
theorem compare_extrema {ι κ : Type} [LinearOrder ι] [Nonempty ι]
    [LinearOrder κ] [Nonempty κ] {f : ι → ℝ} {g : κ → ℝ}
    (hf : BoundedRatio f) (hg : BoundedRatio g) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : κ, ∀ᶠ x in atTop,
      ∃ y z, N ≤ y ∧ N ≤ z ∧ d * g y - ε ≤ c * f x ∧ c * f x ≤ d * g z + ε) :
    d * liminf g atTop ≤ c * liminf f atTop ∧ c * limsup f atTop ≤ d * limsup g atTop := by
  constructor
  · apply (div_le_iff₀' hc).mp
    apply (le_liminf_iff hf.2.isCoboundedUnder_ge hf.1).mpr
    intro a ha
    have hl := (div_lt_iff₀' hd).mpr ((lt_div_iff₀' hc).mp ha)
    obtain ⟨b, hab, hb⟩ := exists_between hl
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hb hg.1)
    filter_upwards [h _ (sub_pos.mpr ((div_lt_iff₀' hd).mp hab)) N] with x hx
    obtain ⟨y, z, hy, _, he, _⟩ := hx
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith [mul_lt_mul_of_pos_left (hN y hy) hd]
  · apply (le_div_iff₀' hc).mp
    apply (limsup_le_iff hf.1.isCoboundedUnder_le hf.2).mpr
    intro a ha
    have hl := (lt_div_iff₀' hd).mpr ((div_lt_iff₀' hc).mp ha)
    obtain ⟨b, hb, hab⟩ := exists_between hl
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hb hg.2)
    filter_upwards [h _ (sub_pos.mpr ((lt_div_iff₀' hd).mp hab)) N] with x hx
    obtain ⟨y, z, _, hz, _, he⟩ := hx
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith [mul_lt_mul_of_pos_left (hN z hz) hd]

private theorem enum_count {a : ℕ → ℕ} (ha : StrictMono a) {n : ℕ} {x : ℝ}
    (hl : a n ≤ x) (hu : x < a (n+1)) :
    (n : ℝ) ≤ count (Set.range a) ⌊x⌋₊ ∧ count (Set.range a) ⌊x⌋₊ ≤ n + (1 : ℝ) := by
  rw [count_eq_card]
  let s := (Icc 1 ⌊x⌋₊).filter (· ∈ Set.range a)
  have h₁ : (Icc 1 n).image a ⊆ s := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨hi, hi'⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi.trans (ha.id_le i),
      (ha.monotone hi').trans (Nat.le_floor hl)⟩, i, rfl⟩
  have h₂ : s ⊆ (range (n+1)).image a := by
    intro y hy
    obtain ⟨hy, i, rfl⟩ := mem_filter.mp hy
    have he := (mem_Icc.mp hy).2.trans_lt
      ((Nat.floor_lt ((Nat.cast_nonneg _).trans hl)).mpr hu)
    exact mem_image.mpr ⟨i, mem_range.mpr (ha.lt_iff_lt.mp he), rfl⟩
  have h₃ := card_le_card h₁
  have h₄ := card_le_card h₂
  rw [card_image_of_injective _ ha.injective, Nat.card_Icc, Nat.add_sub_cancel] at h₃
  rw [card_image_of_injective _ ha.injective, card_range] at h₄
  exact_mod_cast And.intro h₃ h₄

/-- Lemma 2.1. Lean indexes the sequence from zero, so a n is the
paper's (n+1)-st element. Zero itself is excluded from the counts. -/
theorem lemma_2_1 {a : ℕ → ℕ} (ha : StrictMono a) :
    lowerDensity (Set.range a) = liminf (fun n : ℕ => (n + 1 : ℝ) / a n) atTop ∧
    upperDensity (Set.range a) = limsup (fun n : ℕ => (n + 1 : ℝ) / a n) atTop := by
  let f := fun n : ℕ => (n + 1 : ℝ) / a n
  have ht : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha.tendsto_atTop
  have hf : BoundedRatio f := by
    constructor
    · apply isBoundedUnder_of_eventually_ge (a := 0)
      exact Eventually.of_forall fun n => by unfold f; positivity
    · apply isBoundedUnder_of_eventually_le (a := 2)
      filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
      have hna : (n : ℝ) ≤ a n := by exact_mod_cast (show n ≤ a n from ha.id_le n)
      exact (div_le_iff₀ (by linarith : (0 : ℝ) < a n)).mpr (by linarith)
  have he : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, 2 / x < ε :=
    fun _ hε => (tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const hε
  have h₁ := compare_extrema hf (bounded_ratio (Set.range a)) one_pos one_pos (by
    intro ε hε N
    filter_upwards [ht.eventually (eventually_ge_atTop N), ht.eventually (he ε hε),
      ht.eventually (eventually_gt_atTop 0)] with n hn hεn hp
    refine ⟨a n, a n, hn, hn, ?_⟩
    have hb := enum_count ha (n := n) (x := a n) le_rfl
      (by exact_mod_cast ha (Nat.lt_succ_self n))
    simp only [one_mul, ratio, f]
    constructor
    · have hl := div_le_div_of_nonneg_right hb.2 hp.le
      linarith
    · have hl := div_le_div_of_nonneg_right hb.1 hp.le
      rw [add_div]
      linarith [show (2 : ℝ) / a n = 2 * (1 / a n) by ring])
  have h₂ := compare_extrema (bounded_ratio (Set.range a)) hf one_pos one_pos (by
    intro ε hε N
    filter_upwards [eventually_ge_atTop (a N : ℝ), he ε hε,
      eventually_gt_atTop (0 : ℝ)] with x hx hεx hp
    have hex : ∃ i, x < (a i : ℝ) := (ht.eventually (eventually_gt_atTop x)).exists
    let n := Nat.find hex - 1
    have hN : N < Nat.find hex := by
      apply ha.lt_iff_lt.mp
      exact_mod_cast hx.trans_lt (Nat.find_spec hex)
    have hl : (a n : ℝ) ≤ x := le_of_not_gt (Nat.find_min hex (by omega : n < Nat.find hex))
    have hu : x < (a (n+1) : ℝ) := by
      rw [show n + 1 = Nat.find hex by omega]
      exact Nat.find_spec hex
    have hb := enum_count ha hl hu
    refine ⟨n+1, n, by omega, by omega, ?_⟩
    simp only [one_mul, ratio, f, Nat.cast_succ]
    constructor
    · have hdiv := div_le_div_of_nonneg_right hb.1 hp.le
      have hdiv' := div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) + 1 + 1) hp hu.le
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at hdiv' ⊢
      rw [add_div _ _ x] at hdiv'
      linarith
    · by_cases hzero : a n = 0
      · have hn : n = 0 := Nat.eq_zero_of_le_zero (hzero ▸ (show n ≤ a n from ha.id_le n))
        have hdiv := div_le_div_of_nonneg_right hb.2 hp.le
        rw [hn, Nat.cast_zero, zero_add] at hdiv
        rw [hzero, Nat.cast_zero, div_zero]
        linarith [show (2 : ℝ) / x = 2 * (1 / x) by ring]
      · have hdiv := (div_le_div_of_nonneg_right hb.2 hp.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hl)
        linarith)
  simp only [one_mul] at h₁ h₂
  exact ⟨le_antisymm h₁.1 h₂.1, le_antisymm h₂.2 h₁.2⟩

end Complements
