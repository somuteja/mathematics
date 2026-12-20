module

public import ProductSets.Polynomial

@[expose] public section

/-! # Bounds uniform in the cardinality of B

The main proof works for sufficiently long blocks. Absorb the finitely
many short lengths to make the estimates valid at every block length.
-/
namespace ProductSets
open Polynomial Filter Real

private theorem extend_bound {P : ℤ[X]} {q : ℕ → ℕ → Prop} {size : ℕ → ℝ}
    (h : UniformBound P q size) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r R : ℕ) (B : Finset ℂ), q r R → Block P B r R →
      1 ≤ size B.card → (R : ℝ) ≤ C * size B.card := by
  obtain ⟨C,hc,he⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨max C N, lt_of_lt_of_le hc (le_max_left _ _), ?_⟩
  intro r R B hq hb hsize
  rcases le_total N R with h|h
  · exact (hN _ h r B hq hb).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (zero_le_one.trans hsize))
  · exact (Nat.cast_le.mpr h).trans ((le_max_right C (N : ℝ)).trans
      (le_mul_of_one_le_right (le_trans hc.le (le_max_left _ _)) hsize))

theorem linear_all_lengths {P : ℤ[X]} {q : ℕ → ℕ → Prop} (h : UniformBound P q Nat.cast) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r R : ℕ) (B : Finset ℂ), q r R → Block P B r R →
      (R : ℝ) ≤ C * B.card := by
  obtain ⟨C,hc,le⟩ := extend_bound h
  refine ⟨C,hc,fun r R B hq hb => ?_⟩
  by_cases hr : R = 0
  · rw [hr,Nat.cast_zero]; positivity
  obtain ⟨x,hx,_⟩ := hb (r+1) (by omega) (by omega)
  exact le r R B hq hb (by exact_mod_cast (show 1 ≤ B.card from Finset.card_pos.mpr ⟨x,hx⟩))

theorem log_all_lengths {P : ℤ[X]} {q : ℕ → ℕ → Prop}
    (h : UniformBound P q (fun n => n * log n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r R : ℕ) (B : Finset ℂ), q r R → Block P B r R →
      2 ≤ B.card → (R : ℝ) ≤ C * B.card * log B.card := by
  obtain ⟨C,hc,le⟩ := extend_bound h
  refine ⟨C,hc,fun r R B hq hb hB => ?_⟩
  rw [mul_assoc]
  apply le _ _ _ hq hb
  have b : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
  have l := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have lt := log_le_log (by norm_num : (0 : ℝ) < 2) b
  nlinarith

/-- Theorem 2.8 with explicit constants and no lower threshold on R. -/
theorem all_lengths (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) :
    (NonlinearFactor P →
      ∃ C : ℝ, 0 < C ∧ ∀ (r R : ℕ) (B : Finset ℂ), Block P B r R →
        (R : ℝ) ≤ C * B.card) ∧
    (¬ NonlinearFactor P → ∀ γ : ℝ, 1 < γ →
      (∃ C : ℝ, 0 < C ∧ ∀ (r R : ℕ) (B : Finset ℂ), (R : ℝ)^γ < r →
        Block P B r R → (R : ℝ) ≤ C * B.card) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (r R : ℕ) (B : Finset ℂ), (r : ℝ) ≤ (R : ℝ)^γ →
        Block P B r R → 2 ≤ B.card → (R : ℝ) ≤ C * B.card * log B.card)) := by
  obtain ⟨a,b⟩ := theorem_2_8 P hd hl
  constructor
  · intro h
    obtain ⟨C,hC,h⟩ := linear_all_lengths (a h)
    exact ⟨C,hC,fun r R B => h r R B trivial⟩
  · intro h γ hγ
    obtain ⟨far,near⟩ := b h γ hγ
    exact ⟨linear_all_lengths far,log_all_lengths near⟩

end ProductSets
