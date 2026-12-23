module

public import Complements.Density

/-! Theorem 1.2. A greedy rule with delayed contributions from the translates. -/
@[expose] public section
noncomputable section
open scoped Classical Pointwise
namespace Complements

/-- Include n when the sumset formed so far has fewer than αn positive
members strictly below n. No later choice can change that count. -/
def greedy (α : ℝ) (B : Set ℕ) : Set ℕ :=
  Nat.strongRec (motive := fun _ => Prop) fun n prev =>
    count ({a | ∃ h : a < n, prev a h} + B) (n - 1) < α * n

theorem mem_greedy (α : ℝ) (B : Set ℕ) (n : ℕ) :
    n ∈ greedy α B ↔ count (greedy α B + B) (n - 1) < α * n := by
  change greedy α B n ↔ _
  unfold greedy
  rw [Nat.strongRec_eq]
  change count ({a | ∃ _ : a < n, a ∈ greedy α B} + B) (n - 1) < α * n ↔ _
  suffices he : count ({a | ∃ _ : a < n, a ∈ greedy α B} + B) (n - 1) =
      count (greedy α B + B) (n - 1) by rw [he]; rfl
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have he : i + 1 ∈ {a | ∃ _ : a < n, a ∈ greedy α B} + B ↔
      i + 1 ∈ greedy α B + B := by
    constructor
    · rintro ⟨a, ⟨_, ha⟩, b, hb, e⟩
      exact ⟨a, ha, b, hb, e⟩
    · rintro ⟨a, ha, b, hb, e⟩
      change a + b = i + 1 at e
      exact ⟨a, ⟨by omega, ha⟩, b, hb, e⟩
  simp only [he]

/-- If a translate contributes at n, its source was chosen at most M steps
earlier. If a translate misses n, its source either failed the test or
would have had to be negative. -/
theorem greedy_bounds {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    {B : Set ℕ} (hne : B.Nonempty) {M : ℕ} (hM : ∀ b ∈ B, b ≤ M) (n : ℕ) :
    α * n - (M + 1 : ℝ) ≤ count (greedy α B + B) n ∧
    count (greedy α B + B) n ≤ α * n + (M + 1 : ℝ) := by
  induction n with
  | zero => simp only [count_zero, Nat.cast_zero, mul_zero]; constructor <;> linarith
  | succ n ih =>
    let S := greedy α B + B
    change α * ↑(n+1) - _ ≤ count S (n+1) ∧ count S (n+1) ≤ _
    rw [count_succ, Nat.cast_succ]
    have ha : α * n ≤ α * (n + 1 : ℝ) := by linarith
    by_cases hn : n + 1 ∈ S
    · rw [ite_eq_left hn]
      refine ⟨by have hh : α * n - (M + 1 : ℝ) ≤ count S n := ih.1; linarith, ?_⟩
      obtain ⟨a, h, b, hb, he⟩ := Set.mem_add.mp hn
      have hg : count S (a-1) < α * a := (mem_greedy _ _ _).mp h
      have hstep := (count_step S (m := a-1) (n := n) (by omega)).2
      have hu : α * a ≤ α * (n + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (show a ≤ n + 1 by omega)) h₀
      have hb' := hM b hb
      have hd : (n : ℝ) ≤ ↑(a - 1) + (M : ℝ) := by
        exact_mod_cast (show n ≤ (a - 1) + M by omega)
      linarith
    · rw [ite_eq_right hn, add_zero]
      refine ⟨?_, ih.2.trans (by linarith)⟩
      obtain ⟨b, hb⟩ := hne
      let a := n + 1 - b
      have hna : a ∉ greedy α B := by
        intro h
        have hpos : 0 < a := by
          by_contra! hle
          have he : a = 0 := by omega
          simpa [he] using (mem_greedy _ _ _).mp h
        exact hn (Set.mem_add.mpr ⟨a, h, b, hb, by omega⟩)
      have hg : α * a ≤ count S (a-1) := le_of_not_gt (mt (mem_greedy _ _ _).mpr hna)
      have hstep := (count_step S (m := a-1) (n := n) (by omega)).1
      have hb' := hM b hb
      have hd : (n : ℝ) + 1 ≤ (a : ℝ) + M := by
        exact_mod_cast (show n + 1 ≤ a + M by omega)
      linarith [mul_le_mul_of_nonneg_left hd h₀,
        mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) M)]

/-- Theorem 1.2 with nonemptiness made explicit. -/
theorem theorem_1_2 {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    {B : Set ℕ} (hf : B.Finite) (hne : B.Nonempty) :
    ∃ A : Set ℕ, HasDensity (A + B) α := by
  obtain ⟨M, hM⟩ := hf.bddAbove
  exact ⟨greedy α B, density_of_bounded_error (greedy_bounds h₀ h₁ hne (M := M) hM)⟩

/-- Exact criterion including the degenerate finite set. -/
theorem finite_complement_iff {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    {B : Set ℕ} (hf : B.Finite) :
    (∃ A : Set ℕ, HasDensity (A + B) α) ↔ B.Nonempty ∨ α = 0 := by
  constructor
  · rintro ⟨A, h⟩
    by_cases hb : B.Nonempty
    · exact Or.inl hb
    · rw [Set.not_nonempty_iff_eq_empty.mp hb, Set.add_empty] at h
      exact Or.inr (h.unique density_empty)
  · rintro (hb | rfl)
    · exact theorem_1_2 h₀ h₁ hf hb
    · exact ⟨∅, by simpa using density_empty⟩

end Complements
