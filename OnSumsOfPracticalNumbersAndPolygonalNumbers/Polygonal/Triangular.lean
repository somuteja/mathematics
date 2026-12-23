module

public import Polygonal.Multiplication
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace Practical
open Nat

theorem lemma_4 {m n : ℕ} (hm : IsPractical m) (hn : 0 < n) (h : n ≤ sigma m + 1) :
    IsPractical (m*n) := hm.mul hn h

/-- Lemma 3.1 of [8]. The proof also works for k = 0. -/
theorem power_two_mul {k m : ℕ} (hm : 0 < m) (hle : m ≤ 2^(k+1)) :
    IsPractical (2^k*m) := by
  have h := sigma_order_pow (by decide : 0 < 1) prime_two (by decide)
    (by have := sigma_ge (by decide : 0 < 1); omega)
    (by rw [divisors_one]; exact .start) k
  rw [one_mul] at h
  have hp : 0 < 2^k := by positivity
  have hpr : IsPractical (2^k) :=
    ⟨hp,fun r _ hr => h.1.represent r (hr.trans (sigma_ge hp))⟩
  exact lemma_4 hpr hm (hle.trans h.2)

/-- Lemma 3.2 of [8]. The reflection works already at k = 1. -/
theorem reflect_root {m : ℕ} (hm : m ≡ 1 [MOD 8]) (k : ℕ) (hk : 1 ≤ k) :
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

def triangular (k : ℕ) := k*(k+1)/2

lemma twice_triangular (k : ℕ) : 2 * triangular k = k*(k+1) := by
  unfold triangular
  have h : 2 ∣ k*(k+1) := by
    rcases Nat.even_or_odd k with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (h.add_one)) _
  exact Nat.mul_div_cancel' h

theorem lemma_3 (m n : ℕ) (hm : 0 < m) (_hn : 0 < n) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2^m-1 ∧ x^2 ≡ 8*n+1 [MOD 2^(m+2)] := by
  obtain ⟨x,hx,hl,he⟩ := reflect_root (m := 8*n+1) (by simp [ModEq]) m hm
  exact ⟨x,hx,by omega,he⟩

theorem lemma_5 {x : ℕ} (hx : Odd x) :
    ∃ k : ℕ, (x^2-1)/8 = triangular k ∧ x^2 = 8*triangular k + 1 := by
  obtain ⟨k,rfl⟩ := hx
  have e : (2*k+1)^2 = 8*triangular k + 1 := by nlinarith [twice_triangular k]
  exact ⟨k,by omega,e⟩

/-- Theorem 1 (Sun's conjecture). Use log base 4 for the floor of log₂ √(8n+1). -/
theorem theorem_1 (n : ℕ) (hn : 0 < n) :
    ∃ P k : ℕ, IsPractical P ∧ n = P + triangular k := by
  let m := Nat.log 4 (8*n+1)
  have hm : 1 ≤ m := le_log_of_pow_le (by decide : 1 < 4) (by simp; omega)
  obtain ⟨x,hx,hl,he⟩ := lemma_3 m n hm hn
  have hlt : x < 2^m := by omega
  have e : (2^m : ℕ)^2 = 4^m := by rw [← pow_mul, mul_comm m, pow_mul]; rfl
  have hxn : x^2 < 8*n+1 :=
    (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).trans_le
      (e.le.trans (pow_log_le_self 4 (by omega)))
  obtain ⟨s,hs⟩ := (modEq_iff_exists_eq_add hxn.le).mp he
  have hs' : 0 < s := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hs; omega
  have htop : 8*n+1 < 2^(m+2)*2^m := by
    rw [show 2^(m+2)*2^m = 4^(m+1) by rw [pow_add, pow_succ 4, ← e]; ring]
    exact lt_pow_succ_log_self (by decide) _
  have hle : s ≤ 2^m := Nat.le_of_mul_le_mul_left (by omega : 2^(m+2)*s ≤ 2^(m+2)*2^m)
    (by positivity)
  have hodd : Odd x := by
    have h2 := he.of_dvd (dvd_pow_self 2 (by omega : m+2 ≠ 0))
    rw [← odd_pow_iff (by decide : 2 ≠ 0), Nat.odd_iff] -- parity
    unfold ModEq at h2
    omega
  obtain ⟨k,_,hk⟩ := lemma_5 hodd
  refine ⟨2^(m-1)*s,k,power_two_mul hs' (by rwa [Nat.sub_add_cancel hm]),?_⟩
  rw [show 2^(m+2)*s = 8*(2^(m-1)*s) by
    rw [show m+2 = m-1+3 by omega, pow_add]; ring] at hs
  omega

end Practical
