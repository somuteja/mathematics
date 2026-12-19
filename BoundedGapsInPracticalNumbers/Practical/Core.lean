module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Nat Finset
namespace Practical

/-- The product of the full prime powers in n for primes strictly below p. -/
def prior (n p : ℕ) : ℕ :=
  (n.factorization.filter (· < p)).prod (· ^ ·)

def sigma (n : ℕ) := ∑ d ∈ n.divisors, d

def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → ∃ s ⊆ n.divisors, ∑ d ∈ s, d = r

/-- For an odd n > 1 the least prime would have to be at most 1. -/
def B (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p ≤ prior n p

variable {m n p q : ℕ}

theorem prior_eq_prod (n p : ℕ) :
    prior n p = ∏ q ∈ n.primeFactors with q < p, q ^ n.factorization q := by
  rw [prior, Finsupp.prod, Finsupp.support_filter, support_factorization]
  apply prod_congr rfl
  intro q hq
  rw [Finsupp.filter_apply_pos (· < p) _ (mem_filter.mp hq).2]

lemma prior_pos (n p : ℕ) : 0 < prior n p := by
  apply Nat.pos_of_ne_zero
  apply Finsupp.prod_ne_zero_iff.mpr
  intro i hi
  rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
  have hi0 : n.factorization i ≠ 0 := by split at hi <;> simp_all
  have h : i ∈ n.primeFactors := Finsupp.mem_support_iff.mpr hi0
  exact pow_ne_zero _ (prime_of_mem_primeFactors h).ne_zero

lemma prior_factors (n p q : ℕ) :
    (prior n p).factorization q = if q < p then n.factorization q else 0 := by
  unfold prior
  rw [factorization_prod_pow_eq_self_of_le_factorization (n := n), Finsupp.filter_apply]
  intro x
  simp only [Finsupp.filter_apply]
  split <;> omega

lemma prior_dvd (hn : 0 < n) (p : ℕ) : prior n p ∣ n := by
  apply (factorization_le_iff_dvd (prior_pos n p).ne' hn.ne').mp
  intro q
  rw [prior_factors]
  split <;> simp

lemma prior_lt_prime (hq : q.Prime) (hd : q ∣ prior n p) : q < p := by
  have h : (prior n p).factorization q ≠ 0 :=
    Finsupp.mem_support_iff.mp (mem_primeFactors.mpr ⟨hq, hd, (prior_pos n p).ne'⟩)
  by_contra! h'
  simp [prior_factors, h'.not_gt] at h

lemma dvd_prior (hn : 0 < n) (hd : m ∣ n)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → q < p) : m ∣ prior n p := by
  have hm := ne_zero_of_dvd_ne_zero hn.ne' hd
  apply (factorization_prime_le_iff_dvd hm (prior_pos n p).ne').mp
  intro q hq
  rw [prior_factors]
  by_cases hdq : q ∣ m
  · rw [ite_eq_left (h q hq hdq)]
    exact (factorization_le_iff_dvd hm hn.ne').mpr hd q
  · simp [factorization_eq_zero_of_not_dvd hdq]

lemma prior_prior (n : ℕ) (h : q ≤ p) : prior (prior n p) q = prior n q := by
  apply factorization_inj (prior_pos _ _).ne' (prior_pos _ _).ne'
  ext x
  simp only [prior_factors]
  split <;> first | rfl | (split <;> first | rfl | omega)

/-- Strip the largest prime power. -/
lemma split_max (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ a : ℕ, n = prior n p * p ^ (a + 1) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hs : n.primeFactors.Nonempty := ⟨q, mem_primeFactors.mpr ⟨hq,hqn,hn0⟩⟩
  let p := n.primeFactors.max' hs
  have hmem : p ∈ n.primeFactors := max'_mem _ _
  obtain ⟨hp,hd,_⟩ := mem_primeFactors.mp hmem
  have he : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
  refine ⟨p,hp,hd,n.factorization p - 1,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n.factorization p)]
  apply factorization_inj hn0 (mul_ne_zero (prior_pos _ _).ne' (pow_ne_zero _ hp.ne_zero))
  rw [factorization_mul (prior_pos _ _).ne' (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  ext x
  rw [Finsupp.add_apply, prior_factors, Finsupp.single_apply]
  rcases lt_trichotomy x p with h|h|h
  · simp [h,h.ne']
  · simp [h]
  · have hx : n.factorization x = 0 := by
      by_contra hne
      exact h.not_ge (le_max' _ _ (show x ∈ n.primeFactors from Finsupp.mem_support_iff.mpr hne))
    simp [hx,h.ne,h.not_gt]

lemma prior_smaller (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) : prior n p < n :=
  lt_of_le_of_ne (le_of_dvd hn (prior_dvd hn p)) fun e =>
    (lt_irrefl p) (prior_lt_prime hp (e.symm ▸ hd : p ∣ prior n p))

theorem B.one : B 1 := by
  exact ⟨by decide, fun p hp hd _ => (hp.not_dvd_one hd).elim⟩

lemma B.prior_mem (h : B n) (p : ℕ) : B (prior n p) := by
  refine ⟨prior_pos _ _, fun q hq hd ho => ?_⟩
  rw [prior_prior n (prior_lt_prime hq hd).le]
  exact h.2 q hq (hd.trans (prior_dvd h.1 p)) ho

lemma B.even (h : B n) (hn : 1 < n) : Even n := by
  rw [even_iff_two_dvd]
  obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hs : n.primeFactors.Nonempty := ⟨q,mem_primeFactors.mpr ⟨hq,hqn,h.1.ne'⟩⟩
  let p := n.primeFactors.min' hs
  obtain ⟨hp,hd,_⟩ := mem_primeFactors.mp (show p ∈ n.primeFactors from min'_mem _ _)
  by_cases e : p = 2
  · exact e ▸ hd
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd
    (lt_of_lt_of_le hp.one_lt (h.2 p hp hd e)).ne'
  exact ((prior_lt_prime hr hrd).not_ge (min'_le _ _
    (mem_primeFactors.mpr ⟨hr,hrd.trans (prior_dvd h.1 _),h.1.ne'⟩))).elim

/-- The factorization description including the exceptional member 1. -/
theorem B_iff (n : ℕ) :
    B n ↔ n = 1 ∨ (1 < n ∧ Even n ∧ ∀ p ∈ n.primeFactors, 3 ≤ p →
      p ≤ ∏ q ∈ n.primeFactors with q < p, q ^ n.factorization q) := by
  constructor
  · intro h
    by_cases he : n = 1
    · exact Or.inl he
    have hn : 1 < n := by have := h.1; omega
    refine Or.inr ⟨hn, h.even hn, ?_⟩
    intro p hmem hp
    obtain ⟨hpr, hd, _⟩ := mem_primeFactors.mp hmem
    rw [← prior_eq_prod]
    exact h.2 p hpr hd (by omega)
  · rintro (rfl | ⟨hn, _, h⟩)
    · exact B.one
    refine ⟨by omega, ?_⟩
    intro p hp hd ho
    rw [prior_eq_prod]
    exact h p (mem_primeFactors.mpr ⟨hp, hd, by omega⟩) (by have := hp.two_le; omega)

/-- Removing one copy of a largest prime leaves all the relevant earlier
prime powers unchanged. -/
theorem B.remove_largest (h : B n) (hp : p.Prime) (hd : p ∣ n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) : B (n / p) := by
  have hm := Nat.div_pos (le_of_dvd h.1 hd) hp.pos
  refine ⟨hm, ?_⟩
  intro q hq hqd ho
  have hqn := hqd.trans (Nat.div_dvd_of_dvd hd)
  have hqp := hmax q hq hqn
  have he : prior n q = prior (n / p) q := by
    apply factorization_inj (prior_pos _ _).ne' (prior_pos _ _).ne'
    ext r
    rw [prior_factors, prior_factors]
    split
    · have he := factorization_mul hm.ne' hp.ne_zero
      rw [Nat.div_mul_cancel hd, hp.factorization] at he
      rw [he, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by omega), add_zero]
    · rfl
  rw [← he]
  exact h.2 q hq hqn ho

/-- Absorption, including the case that a new prime falls between old primes. -/
theorem B.absorb (h : B n) (hm : 0 < m) (hb : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ n) :
    B (n * m) := by
  have hn := h.1
  have hnm := Nat.mul_pos hn hm
  refine ⟨hnm, fun p hp hd ho => ?_⟩
  let S := n.primeFactors.filter (p ≤ ·)
  by_cases hs : S.Nonempty
  · let q := S.min' hs
    obtain ⟨hqmem,hpq⟩ := mem_filter.mp (show q ∈ S from min'_mem _ _)
    obtain ⟨hq,hqd,_⟩ := mem_primeFactors.mp hqmem
    have hp2 := hp.two_le
    refine hpq.trans ((h.2 q hq hqd (by omega)).trans (le_of_dvd (prior_pos _ _) ?_))
    apply dvd_prior hnm ((prior_dvd hn q).trans (dvd_mul_right n m))
    intro r hr hrd
    by_contra! hpr
    exact (prior_lt_prime hr hrd).not_ge (min'_le S r (mem_filter.mpr
      ⟨mem_primeFactors.mpr ⟨hr,hrd.trans (prior_dvd hn q),hn.ne'⟩,hpr⟩))
  · have small : ∀ q : ℕ, q.Prime → q ∣ n → q < p := by
      intro q hq hqd
      by_contra! hle
      exact hs ⟨q,mem_filter.mpr ⟨mem_primeFactors.mpr ⟨hq,hqd,hn.ne'⟩,hle⟩⟩
    have hpm := (hp.dvd_mul.mp hd).resolve_left (fun d => (lt_irrefl p) (small p hp d))
    exact (hb p hp hpm).trans (le_of_dvd (prior_pos _ _)
      (dvd_prior hnm (dvd_mul_right n m) small))

theorem B.mul_le (h : B n) (hm : 0 < m) (hle : m ≤ n) : B (n * m) :=
  h.absorb hm fun _ _ hd => (le_of_dvd hm hd).trans hle

theorem B.mul_pow (h : B n) (hp : 0 < p) (hle : p ≤ n) (a : ℕ) : B (n * p ^ a) :=
  h.absorb (pow_pos hp a) fun _ hq hd => (le_of_dvd hp (hq.dvd_of_dvd_pow hd)).trans hle

theorem B.two : B 2 := by
  refine ⟨by decide, fun p hp hd ho => ?_⟩
  have := le_of_dvd (by decide : 0 < 2) hd
  have := hp.two_le
  omega

end Practical
