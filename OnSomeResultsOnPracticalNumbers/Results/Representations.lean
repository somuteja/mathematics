module

public import Results.Obstructions
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace Practical

/-- Explicit CRT subprogressions of the seven progressions in the paper.
Each has m ≡ 16 (mod 19) as well. -/
theorem other_classes (j : ℕ) (hj : j < 8) (hne : j ≠ 1) :
    {k : ℕ | ¬ SquarePlusPractical (8*k+j)}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  interval_cases j
  · refine ⟨948919 + 1141140*N, ?_, by omega⟩
    apply obstruct_eight <;> omega
  · contradiction
  · refine ⟨54 + 57*N, ?_, by omega⟩
    apply obstruct_two <;> omega
  · refine ⟨4 + 57*N, ?_, by omega⟩
    apply obstruct_two <;> omega
  · refine ⟨520991 + 570570*N, ?_, by omega⟩
    apply obstruct_eight <;> omega
  · refine ⟨1044 + 1995*N, ?_, by omega⟩
    apply obstruct_four <;> omega
  · refine ⟨25 + 57*N, ?_, by omega⟩
    apply obstruct_two <;> omega
  · refine ⟨32 + 57*N, ?_, by omega⟩
    apply obstruct_two <;> omega

/-- Theorem 3.3. The k = 0 instance uses 1 = 0² + 1. -/
theorem theorem_3_3 :
    (∀ k : ℕ, SquarePlusPractical (8*k+1)) ∧
    (∀ j : ℕ, j < 8 → j ≠ 1 → {k : ℕ | ¬ SquarePlusPractical (8*k+j)}.Infinite) :=
  ⟨eight_k_add_one,other_classes⟩

end Practical
