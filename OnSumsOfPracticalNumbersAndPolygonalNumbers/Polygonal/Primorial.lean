module

public import Polygonal.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.SumPrimeReciprocals

@[expose] public section
namespace Practical
open Nat Finset

/-- The primorial is practical by successive applications of Lemma 4. -/
lemma practical_primorial (r : ℕ) : IsPractical (primorial r) := by
  induction r with
  | zero => simpa using practical_one
  | succ r ih =>
    have e : primorial (r+1) = if (r+1).Prime then primorial r*(r+1) else primorial r := by
      rw [primorial_add]
      simp [Ico_succ_singleton, filter_singleton]
      split <;> simp
    rw [e]
    split
    · exact ih.mul (by omega) (Nat.add_le_add_right
        (le_primorial_self.trans (sigma_ge ih.1)) _)
    · exact ih

lemma practical_scale {p r : ℕ} (hp : p.Prime) (hr : p ≤ r) (k : ℕ) :
    IsPractical (primorial r*p^k) := by
  induction k with
  | zero => simpa using practical_primorial r
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    have hd := (hp.dvd_primorial_iff.mpr hr).trans (dvd_mul_right (primorial r) (p^k))
    exact ih.mul hp.pos (((le_of_dvd ih.1 hd).trans (sigma_ge ih.1)).trans (by omega))

/-- Use complementary divisors to express σ(m)/m. -/
lemma sigma_reciprocals (m : ℕ) :
    (sigma m : ℝ) = (∑ d ∈ m.divisors, (1 : ℝ)/d) * m := by
  unfold sigma
  rw [← sum_div_divisors m (fun d => d), Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.cast_div (dvd_of_mem_divisors hd)
    (by exact_mod_cast (pos_of_mem_divisors hd).ne' : (d : ℝ) ≠ 0)]
  ring

/-- The primorial divisor sum contains the divergent sum of reciprocal
primes. This proves unboundedness of the product ∏ (1 + 1/p). -/
lemma large_primorial (p A : ℕ) : ∃ r, p ≤ r ∧ A * primorial r ≤ sigma (primorial r) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := (A : ℝ)) ?_ ?_
  · intro i
    simp only [Pi.zero_apply, Set.indicator]
    split <;> positivity
  intro u
  let r := max p (u.sup id)
  have hle := h r (le_max_left ..)
  have hl : (sigma (primorial r) : ℝ) < (A : ℝ)*primorial r := by exact_mod_cast hle
  rw [sigma_reciprocals] at hl
  have hp : (0 : ℝ) < primorial r := by exact_mod_cast primorial_pos r
  have hsub : u.filter Nat.Prime ⊆ (primorial r).divisors := by
    intro q hq
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    exact mem_divisors.mpr ⟨hq'.dvd_primorial_iff.mpr
      ((le_sup (f := id) hq).trans (le_max_right ..)), primorial_ne_zero _⟩
  simp only [Set.indicator, Set.mem_ofPred_eq, ← sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (le_of_mul_le_mul_right hl.le hp)

/-- The normalized divisor sum increases along divisibility. -/
lemma sigma_scale {A b m : ℕ} (h : A*b ≤ sigma b) (hb : 0 < b) (hm : 0 < m)
    (hd : b ∣ m) : A*m ≤ sigma m := by
  have h' : (A : ℝ)*b ≤ sigma b := by exact_mod_cast h
  rw [sigma_reciprocals] at h'
  have H := (le_of_mul_le_mul_right h' (by exact_mod_cast hb : (0 : ℝ) < b)).trans
    (sum_le_sum_of_subset_of_nonneg (divisors_subset_of_dvd hm.ne' hd) (fun _ _ _ => by positivity))
  have ht : (A : ℝ)*m ≤ sigma m := by
    rw [sigma_reciprocals]
    exact mul_le_mul_of_nonneg_right H (by positivity)
  exact_mod_cast ht

end Practical
