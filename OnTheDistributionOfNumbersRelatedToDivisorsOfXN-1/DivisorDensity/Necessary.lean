module

public import DivisorDensity.Factors

/-! A subgroup argument replaces Möbius inversion for the support condition. -/
@[expose] public section
noncomputable section
open Finset
namespace DivisorDensity

theorem project_large {r i : ℕ} (hi : r < i) : project r (block i) = 1 := by
  apply Units.ext
  change cut r (block i).val = 1
  rw [block_val (by omega), ← map_one (cut r)]
  apply cut_eq.mpr
  intro j hj
  simp [PowerSeries.coeff_X_pow, show j ≠ i by omega]

private def supported (r n : ℕ) : Subgroup (Jet r)ˣ where
  carrier := {u | ∃ k : ℕ → ℤ, (∀ i, ¬ i ∣ n → k i = 0) ∧ project r (series r k) = u}
  one_mem' := ⟨fun _ => 0, fun _ _ => rfl, by simp [series]⟩
  mul_mem' := by
    rintro _ _ ⟨k,hk,rfl⟩ ⟨l,hl,rfl⟩
    refine ⟨fun i => k i + l i, fun i hi => by simp only [hk i hi, hl i hi, add_zero], ?_⟩
    simp only [series, zpow_add, prod_mul_distrib, map_mul]
  inv_mem' := by
    rintro _ ⟨k,hk,rfl⟩
    refine ⟨fun i => -k i, fun i hi => by simp only [hk i hi, neg_zero], ?_⟩
    simp only [series, zpow_neg, prod_inv_distrib, map_inv]

private theorem block_mem {r n i : ℕ} (hi : 0 < i) (hd : i ∣ n) :
    project r (block i) ∈ supported r n := by
  by_cases hr : i ≤ r
  · refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
    · intro j hj
      exact ite_eq_right (by rintro rfl; contradiction)
    · unfold series
      rw [prod_eq_single_of_mem i (mem_Ioc.mpr ⟨hi,hr⟩)]
      · simp
      · intro j _ h
        simp [h]
  · rw [project_large (by omega)]
    exact Subgroup.one_mem _

private theorem phi_mem {r n d : ℕ} (hd : 0 < d) (h : d ∣ n) :
    phi r d ∈ supported r n := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have eq := phi_prod r hd
    rw [← Nat.cons_self_properDivisors hd.ne', prod_cons] at eq
    have t : ∏ i ∈ d.properDivisors, phi r i ∈ supported r n := by
      refine (supported r n).prod_mem (f := phi r) (t := d.properDivisors) ?_
      intro i hi
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hi
      exact ih i lt (Nat.pos_of_dvd_of_pos dv hd) (dv.trans h)
    rw [← mul_div_cancel_right (phi r d) (∏ i ∈ d.properDivisors, phi r i), eq]
    exact Subgroup.div_mem _ (block_mem hd h) t

/-- Lemma 3.2. Every nonzero Euler coordinate is indexed by a divisor of n. -/
theorem modulus_dvd {r n : ℕ} {a : ℕ → ℤ} (h : Good r a n) : modulus r a ∣ n := by
  have hn := h.1
  obtain ⟨s,hs,he⟩ := (good_iff hn).mp h
  have H : project r (series r (exponents r a)) ∈ supported r n := by
    rw [← he]
    exact (supported r n).prod_mem (t := s) (f := phi r) fun i hi =>
      phi_mem (Nat.pos_of_mem_divisors (hs hi)) (Nat.mem_divisors.mp (hs hi)).1
  obtain ⟨k,hk,e⟩ := H
  have hm : Matches r a k := by
    intro i hi
    exact (cut_eq.mp (congrArg Units.val e) i (mem_Ioc.mp hi).2).trans
      (matches_exponents r a i hi)
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨hi,ne⟩ := mem_filter.mp hi
  by_contra hd
  exact ne ((unique_exponents (matches_exponents r a) hm i hi).trans (hk i hd))

end DivisorDensity
