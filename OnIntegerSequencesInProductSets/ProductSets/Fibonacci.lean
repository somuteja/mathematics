module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Section 3. Fibonacci numbers in natural product sets -/

namespace ProductSets
open Nat Finset

/-- Lemma 3.1 in squared form. The indices in the paper start at one. -/
theorem gcd_fib_sq_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hn : 2 < n) :
    gcd (fib m) (fib n) ^ 2 < fib n := by
  rw [← fib_gcd]
  let d := gcd m n
  have dm : d ≤ m := Nat.le_of_dvd hm (gcd_dvd_left _ _)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have dn : 2 * d ≤ n := by
    obtain ⟨k, hk⟩ := show d ∣ n from gcd_dvd_right _ _
    have hk' : 2 ≤ k := by
      by_contra! h
      have := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
      omega
    rw [hk, mul_comm]
    exact Nat.mul_le_mul_left _ hk'
  change fib d ^ 2 < _
  by_cases h : d = 1
  · apply lt_of_lt_of_le _ (fib_mono (show 3 ≤ n by omega))
    rw [h]
    decide
  apply lt_of_lt_of_le _ (fib_mono dn)
  rw [fib_two_mul, sq]
  exact Nat.mul_lt_mul_of_pos_left (by have := fib_lt_fib_succ (n := d) (by omega); omega)
    (fib_pos.mpr hd)

/-- The distinct positive-index Fibonacci values in B · B. -/
noncomputable def fibonacciValues (B : Finset ℕ) : Finset ℕ := by
  classical
  exact ((B ×ˢ B).image fun t => t.1 * t.2).filter (fun x => ∃ n : ℕ, 0 < n ∧ fib n = x)

theorem mem_fibonacciValues {B : Finset ℕ} {x : ℕ} :
    x ∈ fibonacciValues B ↔
      (∃ a ∈ B, ∃ b ∈ B, a * b = x) ∧ ∃ n : ℕ, 0 < n ∧ fib n = x := by
  classical
  simp [fibonacciValues, and_assoc]

private theorem larger_factor_unique {a b c m n : ℕ}
    (ha : a ≤ b) (hm : 0 < m) (hmn : m < n)
    (hs : c * b = fib m) (hl : a * b = fib n) : fib m = fib n := by
  by_cases h : 2 < n
  · have hg := gcd_fib_sq_lt hm hmn h
    have hb : b ≤ gcd (fib m) (fib n) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (fib_pos.mpr hm))
        (Nat.dvd_gcd (hs ▸ dvd_mul_left _ _) (hl ▸ dvd_mul_left _ _))
    exact False.elim (hg.not_ge (calc
      fib n = a * b := hl.symm
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul (ha.trans hb) hb))
  · have : m = 1 := by omega
    have : n = 2 := by omega
    simp_all

/-- Theorem 3.2. Assign to each value the larger factor in any representation. -/
theorem fibonacci_bound (B : Finset ℕ) : (fibonacciValues B).card ≤ B.card := by
  have pick : ∀ x ∈ fibonacciValues B, ∃ b ∈ B, ∃ a ≤ b, ∃ n : ℕ,
      0 < n ∧ a * b = fib n ∧ fib n = x := by
    intro x hx
    obtain ⟨⟨a, ha, b, hb, rfl⟩, n, hn, he⟩ := mem_fibonacciValues.mp hx
    rcases le_total a b with h | h
    · exact ⟨b, hb, a, h, n, hn, he.symm, he⟩
    · exact ⟨a, ha, b, h, n, hn, (mul_comm b a).trans he.symm, he⟩
  choose! b hb a ha n hn he hx using pick
  refine card_le_card_of_injOn b hb ?_
  intro x h y k eq
  rw [← hx x h, ← hx y k]
  rcases lt_trichotomy (n x) (n y) with l | l | l
  · exact larger_factor_unique (ha y k) (hn x h) l (eq ▸ he x h) (he y k)
  · rw [l]
  · exact (larger_factor_unique (ha x h) (hn y k) l (eq.symm ▸ he y k) (he x h)).symm

/-- Equality is attainable for every cardinality. Take F₂ through F_{k+1}. -/
theorem fibonacci_sharp (k : ℕ) :
    ∃ B : Finset ℕ, B.card = k ∧ (fibonacciValues B).card = k := by
  let B := (range k).image fun i => fib (i+2)
  have size : B.card = k := by
    unfold B
    rw [card_image_of_injective _ fib_add_two_strictMono.injective,
      card_range]
  refine ⟨B,size,le_antisymm ((fibonacci_bound B).trans size.le) ?_⟩
  rw [← size]
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have one : 1 ∈ B := mem_image.mpr ⟨0,mem_range.mpr (Nat.zero_lt_of_lt (mem_range.mp hi)),rfl⟩
  exact mem_fibonacciValues.mpr ⟨⟨1,one,_,mem_image_of_mem _ hi,one_mul _⟩,i+2,by omega,rfl⟩

end ProductSets
