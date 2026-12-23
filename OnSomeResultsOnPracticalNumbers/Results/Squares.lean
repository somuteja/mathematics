module

public import Results.Multiplication
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace Practical
open Nat

def SquarePlusPractical (n : ℕ) : Prop :=
  ∃ x P : ℕ, IsPractical P ∧ n = x^2 + P

/-- Lemma 3.1. The proof also works for k = 0. -/
theorem lemma_3_1 {k m : ℕ} (hm : 0 < m) (hle : m ≤ 2^(k+1)) :
    IsPractical (2^k*m) := by
  have h := sigma_order_pow (by decide : 0 < 1) prime_two (by decide)
    (by have := sigma_ge (by decide : 0 < 1); omega)
    (by rw [divisors_one]; exact .start) k
  rw [one_mul] at h
  have hp : 0 < 2^k := by positivity
  have hpr : IsPractical (2^k) :=
    ⟨hp,fun r _ hr => h.1.represent r (hr.trans (sigma_ge hp))⟩
  exact hpr.mul hm (hle.trans h.2)

/-- Lemma 3.2. The reflection works already at k = 1. -/
theorem lemma_3_2 {m : ℕ} (hm : m ≡ 1 [MOD 8]) (k : ℕ) (hk : 1 ≤ k) :
    ∃ x : ℕ, 1 ≤ x ∧ x < 2^k ∧ x^2 ≡ m [MOD 2^(k+2)] := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1,le_rfl,by decide,by simpa using hm.symm⟩
  | succ k hk ih =>
    obtain ⟨x,hx,hlt,he⟩ := ih
    have hodd : ¬ 2 ∣ x := by
      intro hd
      have hd' := ((he.of_dvd (dvd_pow_self 2 (by omega : k+2 ≠ 0))).dvd_iff
        (dvd_refl _)).mp (dvd_pow hd (by decide))
      exact (by decide : ¬ 2 ∣ 1) ((hm.dvd_iff (by decide : 2 ∣ 8)).mp hd')
    obtain ⟨z,hz⟩ := he.symm.dvd
    push_cast at hz
    have hlt' : x < 2^(k+1) := by rw [pow_succ]; omega
    by_cases h : 2 ∣ z
    · refine ⟨x,hx,hlt',ModEq.symm (modEq_iff_dvd.mpr ?_)⟩
      push_cast
      rw [hz, show k+1+2 = k+2+1 by omega, pow_succ _ (k+2)]
      exact mul_dvd_mul (dvd_refl _) h
    · refine ⟨2^(k+1)-x,by omega,by omega,ModEq.symm (modEq_iff_dvd.mpr ?_)⟩
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hlt'.le]
      push_cast
      have heven : (2 : ℤ) ∣ 2^k - x + z := by
        have hd : (2 : ℤ) ∣ 2^k := dvd_pow_self _ (by omega)
        omega
      have e : ((2 : ℤ)^(k+1) - x)^2 - m = 2^(k+2) * (2^k - x + z) := by
        rw [mul_add, ← hz, pow_add, pow_succ]
        ring
      rw [e, show k+1+2 = k+2+1 by omega, pow_succ _ (k+2)]
      exact mul_dvd_mul (dvd_refl _) heven

/-- First half of Theorem 3.3. For n > 1 the square is positive. -/
theorem positive_square {n : ℕ} (hn : n ≡ 1 [MOD 8]) (h : 1 < n) :
    ∃ x P : ℕ, 0 < x ∧ IsPractical P ∧ n = x^2 + P := by
  let k := Nat.log 4 n
  have h4 : 4 ≤ n := by unfold ModEq at hn; omega
  have hk : 1 ≤ k := le_log_of_pow_le (by decide : 1 < 4) (by simpa using h4)
  obtain ⟨x,hx,hlt,he⟩ := lemma_3_2 hn k hk
  have e : (2^k : ℕ)^2 = 4^k := by rw [← pow_mul, mul_comm k, pow_mul]; rfl
  have hxn : x^2 < n :=
    (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).trans_le
      (e.le.trans (pow_log_le_self 4 (by omega)))
  obtain ⟨s,hs⟩ := (modEq_iff_exists_eq_add hxn.le).mp he
  have hs' : 0 < s := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hs; omega
  have htop : n < 2^(k+2)*2^k := by
    rw [show 2^(k+2)*2^k = 4^(k+1) by rw [pow_add, pow_succ 4, ← e]; ring]
    exact lt_pow_succ_log_self (by decide) _
  have hle : s ≤ 2^k := Nat.le_of_mul_le_mul_left (by omega : 2^(k+2)*s ≤ 2^(k+2)*2^k)
    (by positivity)
  exact ⟨x,_,hx,lemma_3_1 hs' (hle.trans (Nat.pow_le_pow_right (by decide) (by omega))),hs⟩

theorem eight_k_add_one (k : ℕ) : SquarePlusPractical (8*k+1) := by
  by_cases h : k = 0
  · exact ⟨0,1,practical_one,by simp [h]⟩
  obtain ⟨x,P,_,hp,he⟩ := positive_square (n := 8*k+1) (by simp [ModEq]) (by omega)
  exact ⟨x,P,hp,he⟩

end Practical
