module

public import RamanujanFloors.Inverse

/-! The corrected inverse chains of Theorem 1. Outside the indicated interval
the choice of g is immaterial. -/
@[expose] public section
namespace RamanujanFloors

variable {S : Set ℝ} {f : ℝ → ℝ} {m a b : ℤ}

/-- The increasing chain, assuming the leftmost preimage is nonnegative. -/
theorem theorem1_increasing_chain (hS : ∀ c : ℤ, 0 < c → (c : ℝ) ∈ S)
    (hf : StrictMonoOn f S) (h : Avoids f m a b) (n : ℤ) (g : ℤ → ℝ)
    (hinv : ∀ z ∈ Set.Icc (n*m+a-1) (n*m+b), g z ∈ S ∧ f (g z) = z)
    (h0 : 0 ≤ g (n*m+a-1)) :
    ∀ z ∈ Set.Icc (n*m+a-1) (n*m+b), ⌊g (n*m+a-1)⌋ = ⌊g z⌋ := by
  intro z hz
  obtain ⟨hu, eu⟩ := hinv _ (Set.left_mem_Icc.mpr (hz.1.trans hz.2))
  obtain ⟨hv, ev⟩ := hinv z hz
  apply theorem1_increasing hS hf h n hu hv h0
  · exact eu.ge
  · rw [eu, ev]
    exact_mod_cast hz.1
  · rw [ev]
    exact_mod_cast hz.2

/-- The decreasing chain, assuming the rightmost preimage is nonnegative. -/
theorem theorem1_decreasing_chain (hS : ∀ c : ℤ, 0 < c → (c : ℝ) ∈ S)
    (hf : StrictAntiOn f S) (h : Avoids f m a b) (n : ℤ) (g : ℤ → ℝ)
    (hinv : ∀ z ∈ Set.Icc (n*m+a) (n*m+b+1), g z ∈ S ∧ f (g z) = z)
    (h0 : 0 ≤ g (n*m+b+1)) :
    ∀ z ∈ Set.Icc (n*m+a) (n*m+b+1), ⌊g z⌋ = ⌊g (n*m+b+1)⌋ := by
  intro z hz
  obtain ⟨hu, eu⟩ := hinv _ (Set.right_mem_Icc.mpr (hz.1.trans hz.2))
  obtain ⟨hv, ev⟩ := hinv z hz
  symm
  apply theorem1_decreasing hS hf h n hu hv h0
  · rw [ev]
    exact_mod_cast hz.1
  · rw [ev, eu]
    exact_mod_cast hz.2
  · exact eu.le

end RamanujanFloors
