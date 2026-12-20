module
public import Coefficients.Basic

/-! The three substitution identities of Lemma 2.3. -/
@[expose] public section
open Polynomial
namespace Coefficients

theorem lemma_2_3_a {n p : ℕ} (hp : Nat.Prime p) (h : p ∣ n) :
    cyclotomic (n*p) ℤ = (cyclotomic n ℤ).comp (X ^ p) :=
  (cyclotomic_expand_eq_cyclotomic hp h ℤ).symm

theorem lemma_2_3_b {n p : ℕ} (hp : Nat.Prime p) (h : ¬p ∣ n) :
    cyclotomic (n*p) ℤ * cyclotomic n ℤ = (cyclotomic n ℤ).comp (X ^ p) :=
  (cyclotomic_expand_eq_cyclotomic_mul hp h ℤ).symm

private theorem expand_norm {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p) :
    (normalized d).comp (X^p) = cyclotomic (d*p) ℤ * (if p ∣ d then 1 else normalized d) := by
  by_cases h : p ∣ d
  · have ht := hp.one_lt.trans_le (Nat.le_of_dvd hd h)
    simp [normalized,hd.ne',ht.ne',h,lemma_2_3_a hp h]
  rw [ite_eq_right h,normalized,ite_eq_right hd.ne']
  split <;> simp [lemma_2_3_b hp h]

private theorem twice {n : ℕ} (hn : Odd n) :
    cyclotomic (2*n) ℤ = (normalized n).comp (-X) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · simp [one,normalized,cyclotomic_one,cyclotomic_two,add_comm]
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨d,rfl⟩ := dv
    rw [mul_comm p d] at hn ⊢
    obtain ⟨od,op⟩ := Nat.odd_mul.mp hn
    have hd : 0 < d := by have := Nat.odd_iff.mp od; omega
    have lt : d < d*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hd
    have e := ih d (by rwa [mul_comm p]) od
    have h2 : 1 < 2*d := by omega
    have ht : 1 < d*p := by omega
    have nd : ¬p ∣ 2 := by
      intro h
      have := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp h
      have := Nat.odd_iff.mp op
      omega
    have a := congrArg (fun f : ℤ[X] => f.comp (-X)) (expand_norm hd hp)
    rw [comp_assoc,X_pow_comp,op.neg_pow, show -(X^p : ℤ[X]) = (-X : ℤ[X]).comp (X^p) by simp, ← comp_assoc,
      ← e,mul_comp] at a
    have g := expand_norm (show 0 < 2*d by omega) hp
    simp only [normalized,ite_eq_right (by omega : 2*d ≠ 0),ite_eq_right h2.ne',
      hp.dvd_mul,nd,false_or] at g
    rw [← mul_assoc, normalized,ite_eq_right (by omega : d*p ≠ 0),ite_eq_right ht.ne']
    by_cases h : p ∣ d
    · rw [ite_eq_left h,one_comp,mul_one] at a
      rw [ite_eq_left h,mul_one] at g
      exact g.symm.trans a
    rw [ite_eq_right h,← e] at a
    rw [ite_eq_right h] at g
    exact mul_right_cancel₀ (cyclotomic_ne_zero _ _) (g.symm.trans a)

theorem lemma_2_3_c {n : ℕ} (hn : Odd n) (h : 1 < n) :
    cyclotomic (2*n) ℤ = (cyclotomic n ℤ).comp (-X) := by
  simpa [normalized, h.ne',show n ≠ 0 by omega] using twice hn

end Coefficients
