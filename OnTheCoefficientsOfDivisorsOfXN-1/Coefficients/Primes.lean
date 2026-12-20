module
public import Mathlib.NumberTheory.Chebyshev

/-! A uniform bound on dyadic prime counts would contradict Chebyshev's estimate. -/
@[expose] public section
open Finset Filter Real Chebyshev
namespace Coefficients

theorem lemma_2_2 (t : ℕ) :
    ∃ (b : ℕ) (s : Finset ℕ), 2 ≤ b ∧ s.card = t ∧
      ∀ p ∈ s, Nat.Prime p ∧ b < p ∧ p < 2*b := by
  by_contra! bad
  have bd (k : ℕ) : Nat.primeCounting (2^(k+1)) ≤ 2 + k*t := by
    induction k with
    | zero =>
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact (card_le_card (show Nat.primesLE 2 ⊆ Icc 1 2 from fun i hi =>
        mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hi).2.pos,(Nat.mem_primesLE.mp hi).1⟩)).trans
          (by simp)
    | succ k ih =>
      let b : ℕ := 2^(k+1)
      have hb : 2 ≤ b := by unfold b; rw [pow_succ]; have := Nat.two_pow_pos k; omega
      have e : #(Nat.primesLE (2*b) \ Nat.primesLE b) < t := by
        by_contra! h
        obtain ⟨s,hs,he⟩ := exists_subset_card_eq h
        obtain ⟨p,hp,h⟩ := bad b s hb he
        obtain ⟨a,c⟩ := mem_sdiff.mp (hs hp)
        obtain ⟨l,pr⟩ := Nat.mem_primesLE.mp a
        have gt : b < p := by
          by_contra! g
          exact c (Nat.mem_primesLE.mpr ⟨g,pr⟩)
        have odd := pr.odd_of_ne_two (by omega)
        obtain ⟨j,hj⟩ := odd
        have := h pr gt
        omega
      rw [card_sdiff_of_subset (Nat.primesLE_mono (by omega : b ≤ 2*b)),
        Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at e
      rw [pow_succ' 2 (k+1), Nat.succ_mul k t]
      change Nat.primeCounting b ≤ _ at ih
      change Nat.primeCounting (2*b) ≤ _
      omega
  have lt := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (by positivity : 0 < 1 / ((t:ℝ)+5)))
  obtain ⟨m,hm,h⟩ := ((eventually_ge_atTop 1).and lt).exists
  change (m:ℝ)^2 / 2^m < 1 / ((t:ℝ)+5) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let n : ℕ := 2^(k+1)
  have hn : (0:ℝ) < n := by unfold n; positivity
  have ln : log n = ((k:ℝ)+1) * log 2 := by simp [n,log_pow]
  have lp : 0 < log 2 := log_pos (by norm_num)
  have l : log (n+1 : ℝ) ≤ log n + log 2 := by
    rw [← log_mul hn.ne' (by norm_num)]
    exact log_le_log (by positivity) (by
      have : (1:ℝ) ≤ n := by exact_mod_cast Nat.two_pow_pos (k+1)
      linarith)
  have e := (psi_ge n).trans (psi_le_primeCounting_mul_log n)
  have a : (n.primeCounting : ℝ) ≤ 2 + k * (t:ℝ) := by exact_mod_cast bd k
  rw [ln] at l e
  have u : (n:ℝ) ≤ ((2 + k * (t:ℝ)) * (k+1) + (k+1) + 1) := by
    apply le_of_mul_le_mul_right _ lp
    linarith [mul_le_mul_of_nonneg_right a (show 0 ≤ ((k:ℝ)+1)*log 2 by positivity)]
  unfold n at u
  push_cast at u h
  rw [Nat.succ_eq_add_one] at h
  nlinarith [show 0 ≤ (k:ℝ) * t by positivity, sq_nonneg (k:ℝ)]

end Coefficients
