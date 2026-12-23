module

public import Results.Progression
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

namespace Practical
open Finset

/-- A progression on which the discriminant is a square. -/
lemma splitting_modulus (d : ℤ) :
    ∃ q : ℕ, 0 < q ∧ ∀ p : ℕ, 2 < p → p.Prime → (p : ZMod q) = 1 →
      IsSquare (d : ZMod p) := by
  by_cases hd : d = 0
  · exact ⟨1, by decide, fun p _ _ _ => by simp [hd]⟩
  have h : 1 < 4 * d.natAbs := by omega
  refine ⟨4 * d.natAbs, by omega, ?_⟩
  intro p h2 hp he
  let : Fact p.Prime := ⟨hp⟩
  have hm : p % (4 * d.natAbs) = 1 := by
    rw [← Nat.cast_one (R := ZMod (4*d.natAbs)), ZMod.natCast_eq_natCast_iff'] at he
    rwa [Nat.mod_eq_of_lt h] at he
  by_contra hn
  have hh := (legendreSym.eq_neg_one_iff p).mpr hn
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right d
    (hp.odd_of_ne_two h2.ne'), hm, jacobiSym.one_right] at hh
  norm_num at hh

lemma root_of_square (a b c : ℤ) {p : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (ha : a ≠ 0) (hl : a.natAbs < p)
    (hs : IsSquare ((↑(b^2 - 4*a*c : ℤ) : ZMod p))) :
    ∃ n : ℕ, 0 < n ∧ (p : ℤ) ∣ a*(n : ℤ)^2 + b*n + c := by
  let : Fact p.Prime := ⟨hp⟩
  have ha' : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have hd' : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact hl.not_ge (Nat.le_of_dvd (by omega) hd')
  have h2' : (2 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 2 := fun h => h2.not_ge (Nat.le_of_dvd (by decide) h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  obtain ⟨y,hy⟩ := hs
  push_cast at hy
  let x := (y - b) / (2 * (a : ZMod p))
  refine ⟨x.val + p, by have := hp.pos; omega, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hx : 2 * (a : ZMod p) * x + b = y := by
    rw [show x = _ from rfl, mul_div_cancel₀ _ (mul_ne_zero h2' ha'), sub_add_cancel]
  apply (mul_eq_zero.mp (show (2 * 2 * (a : ZMod p)) *
    (a * x ^ 2 + b * x + c) = 0 from ?_)).resolve_left (mul_ne_zero (mul_ne_zero h2' h2') ha')
  rw [← hx] at hy
  linear_combination -hy

/-- Lemma 2.2, formulated as unbounded finite tail products over Q.
All three coefficients may be signed. -/
theorem lemma_2_2 (a b c : ℤ) (ha : a ≠ 0) (B : ℕ) (C : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, B < p ∧ p.Prime ∧
      ∃ n : ℕ, 0 < n ∧ (p : ℤ) ∣ a*(n : ℤ)^2 + b*n + c) ∧
      C < ∏ p ∈ s, (1 + 1 / (p : ℝ)) := by
  obtain ⟨q,hq,h⟩ := splitting_modulus (b^2 - 4*a*c)
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨s,hs,hl⟩ := progression_product (1 : ZMod q) isUnit_one (B + 2 + a.natAbs) C
  refine ⟨s, fun p hp => ?_, hl⟩
  obtain ⟨hlt,hp',he⟩ := hs p hp
  exact ⟨by omega,hp',root_of_square a b c hp' (by omega) ha (by omega)
    (h p (by omega) hp' he)⟩

/-- Primes in Q below N, with Q as in Lemma 2.2. -/
noncomputable def primeDivisorsBelow (a b c : ℤ) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun p => p.Prime ∧
    ∃ n : ℕ, 0 < n ∧ (p : ℤ) ∣ a*(n : ℤ)^2 + b*n + c

open Filter in
/-- Lemma 2.2 in limit form, with the primes taken in increasing order. -/
theorem lemma_2_2_tendsto (a b c : ℤ) (ha : a ≠ 0) :
    Tendsto (fun N => ∏ p ∈ primeDivisorsBelow a b c N, (1 + 1 / (p : ℝ))) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro C
  obtain ⟨s,hs,hC⟩ := lemma_2_2 a b c ha 0 C
  obtain ⟨M,hM⟩ := s.exists_nat_subset_range
  filter_upwards [eventually_ge_atTop M] with N hN
  refine hC.le.trans (prod_le_prod_of_subset_of_one_le₀ ?_ (by intros; positivity)
    (fun _ _ _ => by simp))
  intro p hp
  exact mem_filter.mpr ⟨range_mono hN (hM hp),(hs p hp).2⟩

end Practical
