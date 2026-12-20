module

public import RamanujanFloors.Approximation
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Ridout

/-! Completion of Theorem 2 using Ridout at 1 with numerator prime 2,
denominator prime 3 and ε = 1/4. No Diophantine estimate is assumed. -/
@[expose] public section
namespace RamanujanFloors

theorem finite_exceptions : {a : ℕ × ℕ | Exceptional a.1 a.2}.Finite := by
  have ht : IsAlgebraic ℚ (1 : ℝ) := isAlgebraic_one
  have hr := ht.finite_setOf_ridout {2} {3} (by simp [Nat.prime_two]) (by simp [Nat.prime_three])
    (show (0 : ℝ) < 1/4 by norm_num)
  refine hr.of_injOn ?_ approximation_injective
  intro a ha
  simp only [Set.mem_ofPred_eq, Finset.prod_singleton]
  exact ridout_bound ha

/-- Theorem 2. The same finite set works for all exponents simultaneously. -/
theorem theorem2 :
    ∃ E : Set (ℕ × ℕ), E.Finite ∧
      (∀ a ∈ E, (a.1 : ℤ) = ⌊(3/2 : ℝ)^a.2⌋) ∧
      ∀ n k : ℕ, 0 < n → 1 < k → (n,k) ∉ E →
        ⌊root k n + root k (n+1)⌋ = ⌊2*root k (n+1/2)⌋ := by
  refine ⟨_, finite_exceptions, fun _ ha => exception_form ha, ?_⟩
  intro n k hn hk h
  exact by_contra fun he => h ⟨hn,hk,he⟩

end RamanujanFloors
