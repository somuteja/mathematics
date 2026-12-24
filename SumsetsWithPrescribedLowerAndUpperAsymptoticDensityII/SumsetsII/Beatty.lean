module
public import SumsetsII.Margins

/-! Lemma 2.4. The two extreme phases suffice for the lower estimate. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Complements Complements.Paper
open scoped Classical Pointwise
namespace SumsetsII

variable {θ δ : ℝ} {u v k : ℕ} {D : Set ℕ}

/-- Inequality (3). The phase bound rules out a carry. -/
theorem upper_strip (hi : Irrational θ) (hp : 1 < θ) (hd : 0 < δ) (hk : 0 < k)
    (hm : ∀ b ∈ D, phase θ u ≤ phase θ b ∧ phase θ b ≤ phase θ v)
    (ht : phase θ v + k*δ ≤ 1) :
    k • restricted θ δ + term θ '' D ⊆
      selected θ (Ioo (phase θ u) (phase θ v + k*δ)) := by
  rw [restricted_eq hi]
  have hp' : 0 < θ := by linarith
  have hkd : k*δ ≤ 1 := by linarith [phase_nonneg θ v]
  intro x hx
  obtain ⟨y,hy,_,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨n,⟨hn,hl,hr⟩,rfl⟩ := beatty_upper hp' hd.le hk hkd hy
  have hn' : 0 < phase θ n := by
    apply lt_of_le_of_ne hl
    intro e
    exact hn.ne (phase_injective hi (by simpa [phase] using e : phase θ 0 = phase θ n))
  have e : θ * ↑(n+b) = (↑(term θ n + term θ b) : ℝ) + (phase θ n + phase θ b) := by
    push_cast
    linarith [decompose hp' n,decompose hp' b]
  have h := hm b hb
  have hu : phase θ n + phase θ b < phase θ v + k*δ := by linarith [h.2]
  obtain ⟨hf,hp''⟩ := split_unique e (add_nonneg hl (phase_nonneg _ _)) (hu.trans_le ht)
  exact ⟨n+b,⟨by omega,by rw [hp'']; linarith [h.1],hp''.trans_lt hu⟩,hf⟩

theorem finite_misses (hi : Irrational θ) (hp : 1 < θ) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hu : u ∈ D) (hv : v ∈ D) {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    (selected θ (trimmed θ δ ε u v k) \ (k • restricted θ δ + term θ '' D)).Finite := by
  apply ((lemma_2_2 hi hp hd hd' k u he).union (lemma_2_2 hi hp hd hd' k v he)).subset
  rintro _ ⟨⟨n,⟨hn,h⟩,rfl⟩,hne⟩
  obtain ⟨⟨b,j⟩,hij,hc⟩ := mem_iUnion₂.mp h
  obtain ⟨hb,hj⟩ := Finset.mem_product.mp hij
  have aux (hb' : b ∈ D) :
      term θ n ∈ selected θ (⋃ j ∈ Finset.range k, cell (phase θ b) δ ε j) \
        (k • restricted θ δ + {term θ b}) := by
    refine ⟨⟨n,⟨hn,mem_iUnion₂.mpr ⟨j,hj,hc⟩⟩,rfl⟩,fun hx => hne ?_⟩
    have sub : {term θ b} ⊆ term θ '' D := singleton_subset_iff.mpr ⟨b,hb',rfl⟩
    exact Set.add_subset_add Subset.rfl sub hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with rfl|rfl
  · exact Or.inl (aux hu)
  · exact Or.inr (aux hv)

/-- Lemma 2.4. The indices u and v attain the minimum and maximum of the
phases on D. The proof also works for any D with attained extrema. -/
theorem lemma_2_4 (hi : Irrational θ) (hp : 1 < θ) (hd : 0 < δ) (hk : 0 < k)
    (hu : u ∈ D) (hv : v ∈ D)
    (hm : ∀ b ∈ D, phase θ u ≤ phase θ b ∧ phase θ b ≤ phase θ v)
    (ht : phase θ v + k*δ ≤ 1) (hover : phase θ v ≤ phase θ u + k*δ) :
    HasDensity (k • restricted θ δ + term θ '' D)
      ((phase θ v - phase θ u + k*δ)/θ) := by
  have hp' : 0 < θ := by linarith
  have h := (hm v hv).1
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : δ ≤ 1 := by
    linarith [phase_nonneg θ v,mul_le_mul_of_nonneg_right hk' hd.le]
  apply density_of_approx
  · intro a ha
    let ε := (phase θ v - phase θ u + k*δ - a*θ)/(8*k)
    have ha' := (lt_div_iff₀ hp').mp ha
    have he : 0 < ε := div_pos (by linarith) (by positivity)
    let U := selected θ (trimmed θ δ ε u v k)
    let S := k • restricted θ δ + term θ '' D
    obtain ⟨N,hN⟩ := (finite_misses hi hp hd hd' hu hv he k).bddAbove
    refine ⟨U ∩ S,inter_subset_right,volume.real (trimmed θ δ ε u v k)/θ,?_,?_⟩
    · have H : HasDensity U (volume.real (trimmed θ δ ε u v k)/θ) :=
        lemma_2_3 hi hp (indices u v k)
          (fun i => phase θ i.1 + ε + i.2*δ)
          (fun i => phase θ i.1 - ε + (i.2+1:ℝ)*δ) (trimmed_sub he hd h ht)
      apply H.congr
      filter_upwards [eventually_gt_atTop N] with x hx
      exact ⟨fun hy => ⟨hy,Classical.byContradiction fun H => (not_le.mpr hx) (hN ⟨hy,H⟩)⟩,fun hy => hy.1⟩
    · apply (lt_div_iff₀ hp').mpr
      have eq : 8*k*ε = phase θ v - phase θ u + k*δ - a*θ :=
        mul_div_cancel₀ _ (by positivity)
      linarith [margin_bound he hk h hd hover ht]
  · intro a ha
    refine ⟨_,upper_strip hi hp hd hk hm ht,_,?_,ha⟩
    rw [show phase θ v - phase θ u + k*δ = phase θ v + k*δ - phase θ u by ring]
    exact corollary_2_2 hi hp (phase_nonneg _ _)
      (by linarith [show 0 < (k:ℝ)*δ by positivity]) ht Subset.rfl Ioo_subset_Icc_self

end SumsetsII
