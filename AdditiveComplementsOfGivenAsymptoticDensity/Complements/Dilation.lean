module

public import Complements.Extrema

/-! Property (i). Dilation by a real factor at least one, with rounding down. -/
@[expose] public section
noncomputable section
open Filter Finset
open scoped Classical

namespace Complements

def dilate (θ : ℝ) (S : Set ℕ) : Set ℕ := (fun n : ℕ => ⌊θ * n⌋₊) '' S

theorem floor_strictMono {θ : ℝ} (hθ : 1 ≤ θ) :
    StrictMono (fun n : ℕ => ⌊θ * n⌋₊) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hp : 0 ≤ θ := by linarith
  rw [Nat.cast_succ, mul_add, mul_one]
  exact lt_of_lt_of_le (by rw [Nat.floor_add_one (by positivity)] ; exact Nat.lt_succ_self _)
    (Nat.floor_mono (add_le_add_right hθ (θ * n)))

private theorem dilate_count {θ : ℝ} (hθ : 1 ≤ θ) (S : Set ℕ) {x : ℝ} (hx : 0 < x) :
    count S ⌊x⌋₊ ≤ count (dilate θ S) ⌊θ * x⌋₊ ∧
    count (dilate θ S) ⌊θ * x⌋₊ ≤ count S ⌊x⌋₊ + 1 := by
  let f := fun n : ℕ => ⌊θ * n⌋₊
  have hf : StrictMono f := floor_strictMono hθ
  have hθ' : 0 < θ := by linarith
  let s := fun n => (Icc 1 n).filter (· ∈ S)
  let t := (Icc 1 ⌊θ*x⌋₊).filter (· ∈ dilate θ S)
  have hl : (s ⌊x⌋₊).image f ⊆ t := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    obtain ⟨hi, hn⟩ := mem_filter.mp hn
    obtain ⟨hp, hle⟩ := mem_Icc.mp hi
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hle).trans (Nat.floor_le hx.le)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.trans (hf.id_le n),
      Nat.floor_mono (mul_le_mul_of_nonneg_left hnx hθ'.le)⟩, n, hn, rfl⟩
  have hu : t ⊆ (s (⌊x⌋₊+1)).image f := by
    intro y hy
    obtain ⟨hi, n, hn, rfl⟩ := mem_filter.mp hy
    obtain ⟨hp, hle⟩ := mem_Icc.mp hi
    have hn' : 1 ≤ n := Nat.pos_of_ne_zero (by intro e; simp [e] at hp)
    have hnx : (n : ℝ) ≤ x + 1 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hle
      apply le_of_mul_le_mul_left _ hθ'
      linarith [Nat.lt_floor_add_one (θ * n), Nat.floor_le (mul_pos hθ' hx).le]
    have hle' := Nat.le_floor hnx
    rw [Nat.floor_add_one hx.le] at hle'
    exact mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hn', hle'⟩, hn⟩, rfl⟩
  have h₁ := card_le_card hl
  have h₂ := card_le_card hu
  rw [card_image_of_injective _ hf.injective] at h₁ h₂
  constructor
  · rw [count_eq_card, count_eq_card]
    exact_mod_cast h₁
  · apply le_trans (b := count S (⌊x⌋₊+1))
    · rw [count_eq_card, count_eq_card]
      exact_mod_cast h₂
    · rw [count_succ]
      split <;> linarith

theorem property_i {θ : ℝ} (hθ : 1 ≤ θ) (S : Set ℕ) :
    lowerDensity (dilate θ S) = lowerDensity S / θ ∧
    upperDensity (dilate θ S) = upperDensity S / θ := by
  have hp : 0 < θ := by linarith
  have h (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ x : ℝ in atTop, ratio S x ≤ θ * ratio (dilate θ S) (θ*x) ∧
        θ * ratio (dilate θ S) (θ*x) ≤ ratio S x + ε := by
    have ht : ∀ᶠ x : ℝ in atTop, 1 / x < ε :=
      (tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const hε
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with x hx hx'
    unfold ratio
    rw [show θ * (count (dilate θ S) ⌊θ*x⌋₊ / (θ*x)) =
      count (dilate θ S) ⌊θ*x⌋₊ / x by field_simp]
    obtain ⟨hl, hu⟩ := dilate_count hθ S hx'
    refine ⟨div_le_div_of_nonneg_right hl hx'.le, ?_⟩
    have he := div_le_div_of_nonneg_right hu hx'.le
    rw [add_div] at he
    linarith
  have h₁ := compare_extrema (bounded_ratio S) (bounded_ratio (dilate θ S)) one_pos hp (by
    intro ε hε N
    filter_upwards [h ε hε, (tendsto_id.const_mul_atTop hp).eventually
      (eventually_ge_atTop N)] with x hx hn
    exact ⟨θ*x, θ*x, hn, hn, by linarith [hx.2], by linarith [hx.1]⟩)
  have h₂ := compare_extrema (bounded_ratio (dilate θ S)) (bounded_ratio S) hp one_pos (by
    intro ε hε N
    have ht : Tendsto (fun x : ℝ => x / θ) atTop atTop := tendsto_id.atTop_div_const hp
    filter_upwards [ht.eventually (h ε hε), ht.eventually (eventually_ge_atTop N)] with x hx hn
    rw [mul_div_cancel₀ _ hp.ne'] at hx
    exact ⟨x/θ, x/θ, hn, hn, by linarith [hx.1], by linarith [hx.2]⟩)
  simp only [one_mul] at h₁ h₂
  exact ⟨(eq_div_iff_mul_eq hp.ne').mpr (by rw [mul_comm]; exact le_antisymm h₁.1 h₂.1),
    (eq_div_iff_mul_eq hp.ne').mpr (by rw [mul_comm]; exact le_antisymm h₂.2 h₁.2)⟩

theorem HasDensity.dilate {θ d : ℝ} {S : Set ℕ} (h : HasDensity S d) (hθ : 1 ≤ θ) :
    HasDensity (Complements.dilate θ S) (d / θ) := by
  have hl : lowerDensity S = d := Tendsto.liminf_eq h
  have hu : upperDensity S = d := Tendsto.limsup_eq h
  obtain ⟨hl', hu'⟩ := property_i hθ S
  rw [hl] at hl'
  rw [hu] at hu'
  exact tendsto_of_le_liminf_of_limsup_le hl'.ge hu'.le
    (bounded_ratio _).2 (bounded_ratio _).1

end Complements
