module
public import Coefficients.Basic

/-! Truncated cyclotomic polynomials at twice a product of nearby odd primes. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace Coefficients

def close (b : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Nat.Prime p ∧ b < p ∧ p < 2*b

def index (s : Finset ℕ) := 2 * ∏ p ∈ s, p
def sparse (s : Finset ℕ) : ℤ[X] := 1 + ∑ q ∈ s, X ^ q

theorem index_gt {b : ℕ} {s : Finset ℕ} (h : close b s) : 1 < index s := by
  have : 0 < ∏ p ∈ s, p := prod_pos fun _ hp => (h _ hp).1.pos
  unfold index
  omega

private theorem vanish {r i : ℕ} (h : r < i) : jet r (X ^ i) = 0 := by
  rw [← map_zero (jet r), jet_eq]
  intro j hj
  simp [coeff_X_pow, show j ≠ i by omega]

private theorem expand_jet {r p : ℕ} (hp : 0 < p) {f g : ℤ[X]}
    (h : jet r f = jet r g) : jet r (expand ℤ p f) = jet r (expand ℤ p g) := by
  rw [jet_eq] at h ⊢
  intro j hj
  rw [coeff_expand hp, coeff_expand hp, h _ ((Nat.div_le_self j p).trans hj)]

theorem cluster {b : ℕ} (_hb : 2 ≤ b) (s : Finset ℕ) (hs : close b s) :
    let J := jet (2*b)
    let F := J (cyclotomic (index s) ℤ)
    if Even s.card then F * J (sparse s) = J (1 + X)
    else F * J (1 + X) = J (sparse s) := by
  induction s using Finset.induction_on with
  | empty => simp [index,sparse,cyclotomic_two,add_comm]
  | @insert p s hp ih =>
    have h : close b s := fun i hi => hs i (mem_insert_of_mem hi)
    obtain ⟨pr,gt,_⟩ := hs p (mem_insert_self ..)
    have nd : ¬ p ∣ index s := by
      rw [index,pr.dvd_mul]
      rintro (dv|dv)
      · have := Nat.le_of_dvd (by decide : 0 < 2) dv
        omega
      obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp dv
      exact hp (((h q hq).1.dvd_iff_eq pr.ne_one).mp d ▸ hq)
    let J := jet (2*b)
    have ie : index (insert p s) = index s * p := by
      rw [index,index,prod_insert hp,mul_comm p, mul_assoc]
    have ex : J (expand ℤ p (sparse s)) = 1 := by
      rw [sparse,map_add,map_one,map_sum,map_add,map_one,map_sum]
      rw [sum_eq_zero,add_zero]
      intro q hq
      rw [map_pow,expand_X,← pow_mul]
      apply vanish
      have := (h q hq).2.1
      exact lt_of_lt_of_le (by omega : 2*b < 2*q) (Nat.mul_le_mul_right _ (by omega))
    have ins : J (sparse (insert p s)) = J (sparse s) * J (1 + X ^ p) := by
      have z : J ((∑ q ∈ s, X ^ q) * X ^ p) = 0 := by
        rw [sum_mul,map_sum]
        refine sum_eq_zero fun q hq => ?_
        rw [← pow_add]
        exact vanish (by have := (h q hq).2.1; omega)
      rw [← map_mul,sparse,sparse,sum_insert hp,mul_add,mul_one,add_mul,one_mul,
        map_add J (1 + _),map_add J (X ^ p),z,add_zero,← map_add]
      ring_nf
    specialize ih h
    dsimp only at ih ⊢
    unfold J at ex ins
    rw [card_insert_of_notMem hp,ie,ins]
    by_cases he : Even s.card
    · rw [ite_eq_left he] at ih
      rw [ite_eq_right (by simp [Nat.even_add_one,he])]
      rw [← map_mul] at ih
      have e := expand_jet pr.pos ih
      rw [map_mul, map_mul (jet _), ex, mul_one, map_add, map_one, expand_X,
        cyclotomic_expand_eq_cyclotomic_mul pr nd,map_mul] at e
      rw [map_mul] at ih
      rw [← ih, ← mul_assoc, e]; exact mul_comm ..
    · rw [ite_eq_right he] at ih
      rw [ite_eq_left (Nat.even_add_one.mpr he)]
      rw [← map_mul] at ih
      have e := expand_jet pr.pos ih
      rw [map_mul, map_mul (jet _), ex, map_add, map_one, expand_X,
        cyclotomic_expand_eq_cyclotomic_mul pr nd,map_mul] at e
      rw [map_mul] at ih
      rw [← ih, ← mul_assoc, ← mul_assoc, mul_right_comm _ (J (1+X)), e,one_mul]

end Coefficients
