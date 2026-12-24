import Sumsets.Boundary
import Sumsets.Equal

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

/-- Theorem 2. The witness is chosen before the finite set of shifts. -/
theorem theorem_2 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ A : Set ℕ, ∀ B : Set ℕ, B.Finite → B.Nonempty →
      lowerDensity (A+B) = a ∧ upperDensity (A+B) = b := by
  rcases hab.eq_or_lt with rfl|lt
  · rcases ha.eq_or_lt with e|ha
    · subst a
      refine ⟨Complements.Paper.powers,fun B hf _ => ?_⟩
      exact (of_old (by simpa using Complements.Paper.density_powers_add 1 hf)).pair
    rcases hb.eq_or_lt with rfl|hb
    · refine ⟨Set.univ,fun B _ hn => ?_⟩
      obtain ⟨b,hb⟩ := hn
      apply Density.pair
      apply of_old
      apply Complements.density_univ.congr
      filter_upwards [eventually_ge_atTop b] with n hn
      exact ⟨fun _ => Set.mem_add.mpr ⟨n-b,Set.mem_univ _,b,hb,Nat.sub_add_cancel hn⟩,
        fun _ => Set.mem_univ _⟩
    exact ⟨_,equal_translates ha hb⟩
  rcases ha.eq_or_lt with e|ha
  · subst a
    rcases hb.eq_or_lt with rfl|hb
    · exact extreme
    have h := (fixed_fraction (sub_pos.mpr hb) (by linarith)).1
    rw [sub_sub_cancel] at h
    exact ⟨_,h⟩
  rcases hb.eq_or_lt with rfl|hb
  · exact ⟨_,(fixed_fraction ha lt.le).2⟩
  exact geometric_translates ha lt hb

end Sumsets
