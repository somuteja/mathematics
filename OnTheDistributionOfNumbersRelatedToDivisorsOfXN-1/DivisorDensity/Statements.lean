module

public import DivisorDensity.Sufficient

/-! Coefficient formulations of the auxiliary results, with the signs of the
ordinary cyclotomic polynomials made explicit. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace DivisorDensity

/-- Lemma 3.1 with unique zero extension of the finite tuple of exponents. -/
theorem lemma_3_1 (r : ℕ) (a : ℕ → ℤ) :
    ∃! k : ℕ → ℤ, (∀ i ∉ Ioc 0 r, k i = 0) ∧ Matches r a k := by
  let k := fun i => if i ∈ Ioc 0 r then exponents r a i else 0
  have he : series r k = series r (exponents r a) :=
    series_congr fun i hi => ite_eq_left hi
  have hk : Matches r a k := by
    unfold Matches
    rw [he]
    exact matches_exponents r a
  refine ⟨k, ⟨fun i hi => ite_eq_right hi, hk⟩, ?_⟩
  rintro l ⟨hz,hl⟩
  funext i
  by_cases h : i ∈ Ioc 0 r
  · exact unique_exponents hl hk i h
  · exact (hz i h).trans (ite_eq_right h).symm

/-- Lemma 3.3 for the original, unnormalized cyclotomic polynomials. -/
theorem lemma_3_3 {ι : Type*} {s : Finset ι} {p q : ι → ℕ} {d r : ℕ}
    (hd : 0 < d) (e : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime ∧ r < p i ∧ ¬p i ∣ d)
    (hq : ∀ i ∈ s, (q i).Prime ∧ r < q i ∧ ¬q i ∣ d)
    (ip : Set.InjOn p s) (iq : Set.InjOn q s) :
    ∀ j ≤ r, (cyclotomic (d * ∏ i ∈ s, p i ^ e i) ℤ).coeff j =
      (cyclotomic (d * ∏ i ∈ s, q i ^ e i) ℤ).coeff j := by
  by_cases h : ∀ i ∈ s, e i = 0
  · have he (b : ι → ℕ) : ∏ i ∈ s, b i ^ e i = 1 :=
      prod_eq_one fun i hi => by rw [h i hi, pow_zero]
    rw [he p, he q]
    exact fun _ _ => rfl
  push Not at h
  obtain ⟨i,hi,hne⟩ := h
  have big (b : ι → ℕ) (hb : ∀ i ∈ s, (b i).Prime ∧ r < b i ∧ ¬b i ∣ d) :
      normalized (d * ∏ i ∈ s, b i ^ e i) = cyclotomic (d * ∏ i ∈ s, b i ^ e i) ℤ := by
    have pos := Nat.mul_pos hd (prod_pos (s := s) (f := fun j => b j ^ e j)
      fun j hj => pow_pos (hb j hj).1.pos _)
    have dv : b i ∣ d * ∏ j ∈ s, b j ^ e j :=
      dvd_mul_of_dvd_right ((dvd_pow_self _ hne).trans (dvd_prod_of_mem (fun j => b j ^ e j) hi)) _
    have lt := (hb i hi).1.one_lt.trans_le (Nat.le_of_dvd pos dv)
    simp [normalized, pos.ne', lt.ne']
  have H := congrArg Units.val (replace_primes hd e hp hq ip iq)
  rw [phi_val, phi_val, big p hp, big q hq] at H
  exact jet_eq.mp H

/-- Lemma 3.4. The sign on the right is negative exactly at d = 1. -/
theorem lemma_3_4 {r d p q : ℕ} (hd : 0 < d) (le : d ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hrp : r < p) (hrq : r < q) (hne : p ≠ q) :
    ∀ j ≤ r, (cyclotomic (d*p*q) ℤ).coeff j =
      (if d = 1 then -cyclotomic d ℤ else cyclotomic d ℤ).coeff j := by
  have e := phi_two hd hp hq hrp hrq hne
    (fun dv => hrp.not_ge ((Nat.le_of_dvd hd dv).trans le))
    (fun dv => hrq.not_ge ((Nat.le_of_dvd hd dv).trans le))
  have h := congrArg Units.val e
  have lt := hq.one_lt.trans_le (Nat.le_mul_of_pos_left q (Nat.mul_pos hd hp.pos))
  rw [phi_val, phi_val] at h
  simpa only [normalized, ite_eq_right hd.ne', ite_eq_right lt.ne',
    ite_eq_right (show d*p*q ≠ 0 by omega)] using (jet_eq.mp h)

end DivisorDensity
