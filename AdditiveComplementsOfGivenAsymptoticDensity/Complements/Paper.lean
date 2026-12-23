module

public import Complements.Paper.Greedy
public import Complements.Paper.Zero
public import Complements.Paper.Periodic
public import Complements.Paper.Beatty
public import Complements.Iterated

/-! The paper's constructions, assembled with their original case splits.
At α = 1 in Theorem 1.3 we use a rotation to obtain all orders at once. -/
@[expose] public section
noncomputable section
open Filter
open scoped Pointwise
namespace Complements.Paper

/-- Section 3, including its two endpoint examples. -/
theorem theorem_1_2 {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    {B : Set ℕ} (hf : B.Finite) (hne : B.Nonempty) :
    ∃ A : Set ℕ, HasDensity (A + B) α := by
  rcases h₀.eq_or_lt with he | h₀
  · subst α
    exact ⟨powers, by simpa using density_powers_add 1 hf⟩
  rcases h₁.eq_or_lt with he | h₁
  · subst α
    obtain ⟨b, hb⟩ := hne
    refine ⟨Set.univ, density_univ.congr ?_⟩
    filter_upwards [eventually_ge_atTop b] with n hn
    exact ⟨fun _ => Set.mem_add.mpr ⟨n-b, Set.mem_univ _, b, hb, Nat.sub_add_cancel hn⟩,
      fun _ => Set.mem_univ _⟩
  exact greedy_solve h₀.le h₁.le hf hne

/-- Scaling numerator and denominator by three ensures m ≥ 3, including
the two small numerators mentioned in Remark 4.1. -/
theorem rational_parameters {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) (hr : ¬Irrational α) :
    ∃ m n : ℕ, 3 ≤ m ∧ m < n ∧ α = (m : ℝ)/n := by
  obtain ⟨q, rfl⟩ := not_not.mp hr
  have hq := Rat.num_pos.mpr (Rat.cast_pos.mp h₀)
  let a := q.num.toNat
  have ha : 0 < a := by unfold a; omega
  have he : (q : ℝ) = (a : ℝ)/q.den := by
    rw [Rat.cast_def]
    have e : (a : ℤ) = q.num := Int.toNat_of_nonneg hq.le
    rw [← e, Int.cast_natCast]
  have hd := q.den_pos
  have hlt : a < q.den := by
    rw [he] at h₁
    exact_mod_cast (div_lt_one (by positivity : (0 : ℝ) < q.den)).mp h₁
  refine ⟨3*a, 3*q.den, by omega, by omega, ?_⟩
  rw [he]
  push_cast
  field_simp

/-- Section 4. Both interior cases use the paper's specific sets. -/
theorem theorem_1_3 {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Set ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ k → HasDensity (j • A) (j * α / k) := by
  rcases h₀.eq_or_lt with he | h₀
  · subst α
    exact ⟨powers, fun j _ _ => by simpa using density_powers j⟩
  rcases h₁.eq_or_lt with he | h₁
  · subst α
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    refine ⟨window (Real.sqrt 2) (1/k), fun j hj hjk => ?_⟩
    rw [mul_div_assoc]
    apply density_sumset irrational_sqrt_two (by positivity) hj
    rw [← mul_div_assoc, mul_one, div_le_one hk']
    exact_mod_cast hjk
  by_cases hi : Irrational α
  · exact ⟨_, irrational_case hi h₀ h₁ hk⟩
  · obtain ⟨m, n, hm, hmn, rfl⟩ := rational_parameters h₀ h₁ hi
    exact ⟨_, rational_case hm hmn hk⟩

end Complements.Paper
