import Sumsets.Interior
import Sumsets.LemmaThree

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

/-- Theorem 1. The repeated pointwise sum allows repeated summands. -/
theorem theorem_1 {k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ A : Set ℕ, lowerDensity (k • A) = a ∧ upperDensity (k • A) = b := by
  rcases hab.eq_or_lt with rfl|lt
  · obtain ⟨A,hA⟩ := Complements.Paper.theorem_1_3 ha hb hk
    have h := hA k (by omega) le_rfl
    rw [mul_div_cancel_left₀ _ (by positivity : (k:ℝ) ≠ 0)] at h
    exact ⟨A,(of_old h).pair⟩
  rcases ha.eq_or_lt with e|ha
  · subst a
    rcases hb.eq_or_lt with rfl|hb
    · exact ⟨broad,lemma_2 (by omega : 1 ≤ k)⟩
    exact (lemma_3 hk lt hb).1
  rcases hb.eq_or_lt with rfl|hb
  · exact (lemma_3 hk ha lt).2
  exact interior ha lt hb hk

end Sumsets
