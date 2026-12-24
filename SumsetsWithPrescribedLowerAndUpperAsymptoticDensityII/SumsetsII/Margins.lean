module
public import SumsetsII.Cells

/-! The four families of endpoint errors in (4). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Complements
open scoped Classical
namespace SumsetsII

def indices (u v k : ℕ) : Finset (ℕ × ℕ) := ({u,v} : Finset ℕ) ×ˢ Finset.range k

def trimmed (θ δ ε : ℝ) (u v k : ℕ) :=
  ⋃ i ∈ indices u v k, cell (phase θ i.1) δ ε i.2

variable {θ δ ε : ℝ} {u v k : ℕ}

theorem trimmed_sub (he : 0 < ε) (hd : 0 < δ)
    (hm : phase θ u ≤ phase θ v) (ht : phase θ v + k*δ ≤ 1) :
    trimmed θ δ ε u v k ⊆ Icc (0:ℝ) 1 := by
  intro x hx
  obtain ⟨⟨b,j⟩,hi,hl,hr⟩ := mem_iUnion₂.mp hx
  simp only [indices,Finset.mem_product,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_range] at hi
  have hj : (j:ℝ)+1 ≤ k := by exact_mod_cast hi.2
  have hb : phase θ b ≤ phase θ v := by rcases hi.1 with rfl|rfl <;> first | exact hm | exact le_rfl
  constructor
  · exact (by dsimp at hl; linarith [phase_nonneg θ b,show 0 ≤ (j:ℝ)*δ by positivity])
  · dsimp at hr
    linarith [mul_le_mul_of_nonneg_right hj hd.le]

private theorem locate_cell {m x : ℝ} (hl : m ≤ x) (hr : x ≤ m+k*δ) (hk : 0 < k) :
    ∃ j < k, m+j*δ ≤ x ∧ x ≤ m+(j+1:ℝ)*δ := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨0,by decide,by simpa,by simpa using hr⟩
  | succ k hk ih =>
    rcases le_total x (m+k*δ) with h|h
    · obtain ⟨j,hj,a,b⟩ := ih h
      exact ⟨j,by omega,a,b⟩
    · exact ⟨k,by omega,h,by simpa only [Nat.cast_succ] using hr⟩

/-- For each extreme phase and each cell discard a closed interval of length
ε at either end. This includes the common endpoint when two strips just touch. -/
theorem margin_bound (he : 0 < ε) (hk : 0 < k)
    (hm : phase θ u ≤ phase θ v) (hd : 0 < δ)
    (hover : phase θ v ≤ phase θ u + k*δ) (ht : phase θ v + k*δ ≤ 1) :
    phase θ v - phase θ u + k*δ - 4*k*ε ≤ volume.real (trimmed θ δ ε u v k) := by
  let S := Ioo (phase θ u) (phase θ v + k*δ)
  let U := trimmed θ δ ε u v k
  let F := indices u v k
  let T (i : ℕ × ℕ) :=
    Icc (phase θ i.1 + i.2*δ) (phase θ i.1 + i.2*δ + ε) ∪
    Icc (phase θ i.1 + (i.2+1:ℝ)*δ - ε) (phase θ i.1 + (i.2+1:ℝ)*δ)
  have cover : S ⊆ U ∪ (⋃ i ∈ F, T i) := by
    intro x hx
    have aux : ∃ b ∈ ({u,v} : Finset ℕ), phase θ b ≤ x ∧ x ≤ phase θ b + k*δ := by
      by_cases h : x ≤ phase θ u + k*δ
      · exact ⟨u,by simp,hx.1.le,h⟩
      exact ⟨v,by simp,hover.trans (le_of_not_ge h),hx.2.le⟩
    obtain ⟨b,hb,h₁,h₂⟩ := aux
    obtain ⟨j,hj,hl,hr⟩ := locate_cell h₁ h₂ hk
    have hi : (b,j) ∈ F := Finset.mem_product.mpr ⟨hb,Finset.mem_range.mpr hj⟩
    by_cases hc : x ∈ cell (phase θ b) δ ε j
    · exact Or.inl (mem_iUnion₂.mpr ⟨(b,j),hi,hc⟩)
    refine Or.inr (mem_iUnion₂.mpr ⟨(b,j),hi,?_⟩)
    simp only [cell,mem_Ioo] at hc
    simp only [T,mem_union,mem_Icc]
    by_cases h : phase θ b + ε + j*δ < x
    · exact Or.inr ⟨by linarith [not_lt.mp (fun g => hc ⟨h,g⟩)],hr⟩
    exact Or.inl ⟨hl,by linarith⟩
  have hU : volume U ≠ ⊤ :=
    measure_ne_top_of_subset (trimmed_sub he hd hm ht) measure_Icc_lt_top.ne
  have hT : volume (⋃ i ∈ F, T i) ≠ ⊤ := by
    apply measure_biUnion_ne_top F.finite_toSet
    exact fun _ _ => (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
  have H := (measureReal_mono cover (measure_union_lt_top
    (lt_top_iff_ne_top.mpr hU) (lt_top_iff_ne_top.mpr hT)).ne).trans (measureReal_union_le _ _)
  have bound : volume.real (⋃ i ∈ F, T i) ≤ 4*k*ε := by
    apply (measureReal_biUnion_finset_le F T).trans
    calc
      _ ≤ ∑ _i ∈ F, 2*ε := by
        apply Finset.sum_le_sum
        intro i _
        apply (measureReal_union_le _ _).trans
        simp only [Real.volume_real_Icc]
        rw [max_eq_left (by linarith),max_eq_left (by linarith)]
        linarith
      _ = (F.card:ℝ)*(2*ε) := by simp
      _ ≤ _ := by
        have hf : F.card ≤ 2*k := by
          unfold F indices
          rw [Finset.card_product,Finset.card_range]
          exact Nat.mul_le_mul_right _ (by simpa using Finset.card_insert_le u ({v} : Finset ℕ))
        have hf' : (F.card:ℝ) ≤ 2*k := by exact_mod_cast hf
        nlinarith
  unfold S at H
  rw [Real.volume_real_Ioo,max_eq_left (by linarith [show 0 ≤ (k:ℝ)*δ by positivity])] at H
  change _ ≤ volume.real U
  linarith

end SumsetsII
