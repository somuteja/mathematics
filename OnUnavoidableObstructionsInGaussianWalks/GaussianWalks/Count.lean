module

public import GaussianWalks.Main
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace GaussianWalks
open Finset

/-- An executable version of the obstruction set. -/
def obstructions (n : ℕ) := (Icc 1 n).filter fun d =>
  |remainder n d| + 1 ≤ (quotient n d : ℤ)

variable {n d k : ℕ}

theorem le_of_mem (h : d ∈ A n) : d ≤ n := by
  have hd := h.1
  by_contra! hw
  by_cases hn : n = 0
  · subst n
    have ht := h.2 {(0,0)} (0,0) (by simp [shift]; exact .start rfl)
    simp [Has,shift] at ht
    omega
  have hq : quotient n d ≤ 1 := by
    unfold quotient
    have := Nat.div_lt_iff_lt_mul hd |>.mpr (show n+d/2 < 2*d by omega)
    omega
  have hh := (theorem_2_1 (by omega) hd).mp h
  rw [abs_eq_max_neg] at hh
  have he := division n d
  rw [show quotient n d = 1 by omega] at he
  simp only [Nat.cast_one,one_mul] at he
  omega

theorem mem_obstructions (hn : 0 < n) : d ∈ obstructions n ↔ d ∈ A n := by
  simp only [obstructions,mem_filter,mem_Icc]
  exact ⟨fun h => (theorem_2_1 hn h.1.1).mpr h.2,
    fun h => ⟨⟨h.1,le_of_mem h⟩,(theorem_2_1 hn h.1).mp h⟩⟩

theorem coe_obstructions (hn : 0 < n) : (obstructions n : Set ℕ) = A n :=
  Set.ext fun _ => mem_obstructions hn

def cutoff (n : ℕ) := Nat.sqrt (2*n)

theorem cutoff_bounds (n : ℕ) :
    cutoff n * cutoff n ≤ 2*n ∧ 2*n < (cutoff n+1)*(cutoff n+1) :=
  ⟨Nat.sqrt_le _,Nat.lt_succ_sqrt _⟩

theorem large_bound (h : cutoff n < d) : 2 * quotient n d ≤ cutoff n + 1 := by
  have ht := (cutoff_bounds n).2
  have hq : quotient n d*d ≤ n + d/2 := Nat.div_mul_le_self _ _
  by_contra! hw
  nlinarith [Nat.mul_le_mul_right d (show cutoff n+2 ≤ 2*quotient n d by omega),
    Nat.mul_le_mul_left (cutoff n+1) (show cutoff n+1 ≤ d from h), show 2*(d/2) ≤ d by omega]

def tailSet (n : ℕ) := (obstructions n).filter (cutoff n < ·)

def fiber (n k : ℕ) := (tailSet n).filter (quotient n · = k)

theorem mem_fiber (hn : 0 < n) : d ∈ fiber n k ↔
    cutoff n < d ∧ d ∈ A n ∧ quotient n d = k := by
  simp only [fiber,tailSet,mem_filter,mem_obstructions hn]
  tauto

private theorem near (hn : 0 < n) (h : d ∈ fiber n k) :
    0 < k ∧ k*d < n+k ∧ n < k*d+k := by
  obtain ⟨_,ha,hk⟩ := (mem_fiber hn).mp h
  have hh := (theorem_2_1 hn ha.1).mp ha
  unfold remainder at hh
  rw [abs_eq_max_neg,hk,← Nat.cast_mul] at hh
  omega

private theorem in_fiber (hn : 0 < n) (hd : cutoff n < d) (hk : 2*k ≤ cutoff n + 1)
    (h₁ : k*d < n+k) (h₂ : n < k*d+k) : d ∈ fiber n k := by
  have eqn : quotient n d = k := by
    apply Nat.div_eq_of_lt_le (by omega)
    rw [add_mul,one_mul]
    omega
  apply (mem_fiber hn).mpr
  refine ⟨hd, (theorem_2_1 hn (by omega)).mpr ?_,eqn⟩
  unfold remainder
  rw [abs_eq_max_neg,eqn,← Nat.cast_mul]
  omega

private theorem candidates (hn : 0 < n) (h : d ∈ fiber n k) :
    d = n/k ∨ (¬ k ∣ n ∧ d = n/k+1) := by
  obtain ⟨hk,lo,hi⟩ := near hn h
  have a := Nat.div_mul_le_self n k
  have b := Nat.lt_mul_div_succ n hk
  by_cases he : d ≤ n/k
  · left; by_contra hne
    nlinarith [Nat.mul_le_mul_left k (show d+1 ≤ n/k by omega)]
  right
  constructor
  · intro hdiv
    nlinarith [Nat.div_mul_cancel hdiv,Nat.mul_le_mul_left k (show n/k+1 ≤ d by omega)]
  · by_contra hne
    nlinarith [Nat.mul_le_mul_left k (show n/k+2 ≤ d by omega)]

theorem fiber_le_two (hn : 0 < n) (k : ℕ) : (fiber n k).card ≤ 2 := by
  have sub : fiber n k ⊆ {n/k,n/k+1} := by
    intro x hx
    simp only [mem_insert,mem_singleton]
    exact (candidates hn hx).imp_right And.right
  exact (card_le_card sub).trans (by simp)

theorem fiber_count (hn : 0 < n) (hk : 0 < k) (h : k*(cutoff n+1) ≤ n)
    (ht : 2*k ≤ cutoff n+1) :
    (fiber n k).card + (if k ∣ n then 1 else 0) = 2 := by
  have hd : cutoff n < n/k := (Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])
  have a := Nat.div_mul_le_self n k
  have b := Nat.lt_mul_div_succ n hk
  have hf := in_fiber hn hd ht (by nlinarith) (by nlinarith)
  by_cases he : k ∣ n
  · have e : fiber n k = {n/k} := by
      ext x
      simp only [mem_singleton]
      exact ⟨fun hx => (candidates hn hx).resolve_right (fun h => h.1 he),by rintro rfl; exact hf⟩
    simp [e,he]
  have hlt : n/k*k < n := lt_of_le_of_ne a fun eq => he ⟨n/k,by rw [mul_comm,eq]⟩
  have hg := in_fiber hn (show cutoff n < n/k+1 by omega) ht (by nlinarith) (by nlinarith)
  have e : fiber n k = {n/k,n/k+1} := by
    ext x
    simp only [mem_insert,mem_singleton]
    exact ⟨fun hx => (candidates hn hx).imp_right And.right,by rintro (rfl|rfl) <;> assumption⟩
  simp [e,he]

def smallDivisors (n b : ℕ) := (Icc 1 b).filter (· ∣ n)

private theorem split_count (hn : 0 < n) :
    (A n).ncard = cutoff n + (tailSet n).card := by
  have e : (obstructions n).filter (fun d => ¬cutoff n < d) = Icc 1 (cutoff n) := by
    ext d
    simp only [mem_filter,mem_Icc,mem_obstructions hn,not_lt]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨corollary_2_4 h.1
      (by rw [sq]; exact Nat.le_sqrt.mp h.2),h.2⟩⟩
  have h := Finset.card_filter_add_card_filter_not (s := obstructions n) (cutoff n < ·)
  rw [e,Nat.card_Icc] at h
  rw [← coe_obstructions hn,Set.ncard_coe_finset]
  unfold tailSet
  omega

/-- Count all full quotient classes and at most one boundary class. -/
theorem count_at (hn : 0 < n) {b : ℕ} (h₁ : b*(cutoff n+1) ≤ n)
    (h₂ : 2*b ≤ cutoff n+1) (h₃ : cutoff n ≤ 2*b+2) :
    (A n).ncard + (smallDivisors n b).card =
      cutoff n + 2*b + (fiber n (b+1)).card := by
  have maps : Set.MapsTo (quotient n) (tailSet n : Set ℕ) (↑(insert (b+1) (Icc 1 b)) : Set ℕ) := by
    intro d hd
    have hf : d ∈ fiber n (quotient n d) := mem_filter.mpr ⟨hd,rfl⟩
    have hp := (near hn hf).1
    have hq := large_bound ((mem_fiber hn).mp hf).1
    simp only [mem_coe,mem_insert,mem_Icc]
    omega
  have ht : (tailSet n).card = (fiber n (b+1)).card + ∑ k ∈ Icc 1 b, (fiber n k).card := by
    rw [card_eq_sum_card_fiberwise maps,sum_insert (by simp)]
    rfl
  have hsum : (∑ k ∈ Icc 1 b, (fiber n k).card) + (smallDivisors n b).card = 2*b := by
    have hs := sum_congr (s₁ := Icc 1 b) (s₂ := Icc 1 b) rfl
      (fun k h => fiber_count hn (mem_Icc.mp h).1
        ((Nat.mul_le_mul_right _ (mem_Icc.mp h).2).trans h₁) (by have := mem_Icc.mp h; omega))
    rw [sum_add_distrib,sum_boole,sum_const,Nat.card_Icc] at hs
    simpa [smallDivisors,mul_comm] using hs
  rw [split_count hn,ht]
  omega

/-- An integer-only version of the corrected count. -/
theorem exact_count (hn : 0 < n) :
    let b := n / (cutoff n+1)
    (A n).ncard + (smallDivisors n b).card =
      cutoff n + 2*b + (fiber n (b+1)).card := by
  intro b
  have h₁ : b*(cutoff n+1) ≤ n := Nat.div_mul_le_self _ _
  have h₂ : n < (cutoff n+1)*(b+1) := Nat.lt_mul_div_succ _ (by omega)
  obtain ⟨hl,hu⟩ := cutoff_bounds n
  apply count_at hn h₁
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

theorem example_20 : A 20 = ({1,2,3,4,5,6,7,10,20} : Set ℕ) := by
  rw [← coe_obstructions (by decide : 0 < 20)]
  have h : obstructions 20 = {1,2,3,4,5,6,7,10,20} := by decide
  simp [h]

end GaussianWalks
