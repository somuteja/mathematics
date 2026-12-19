module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Binary extraction with real arguments and integer exponents. -/
@[expose] public section
namespace Tupper
open Finset
noncomputable section

/-- Floor of the real remainder modulo two. -/
def bit (x : ℝ) : ℤ := ⌊x - 2 * (⌊x / 2⌋ : ℝ)⌋

/-- Even all the distinct terms below the cutoff together cannot carry into it. -/
theorem sum_below (s : Finset ℤ) (b : ℤ) (h : ∀ a ∈ s, a < b) :
    ∑ a ∈ s, (2 : ℝ) ^ a < (2 : ℝ) ^ b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty]
      exact zpow_pos (by norm_num) _
    let a := s.max' hs
    have ha : a ∈ s := s.max'_mem hs
    have low := ih (s.erase a) (erase_ssubset ha) a (by
      intro i hi
      obtain ⟨hne, his⟩ := mem_erase.mp hi
      exact lt_of_le_of_ne (s.le_max' i his) hne)
    rw [← sum_erase_add _ _ ha]
    calc
      _ < (2 : ℝ) ^ a + 2 ^ a := add_lt_add_left low _
      _ = (2 : ℝ) ^ (a + 1) := by rw [zpow_add₀ (by norm_num), zpow_one]; ring
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (h a ha)

private theorem split_power (a : ℤ) :
    (2 : ℝ) ^ a = (if a < 0 then (2 : ℝ) ^ a else 0) +
      (if a = 0 then 1 else 0) +
      2 * ((if 0 < a then (2 : ℕ) ^ (a - 1).toNat else 0 : ℕ) : ℝ) := by
  rcases lt_trichotomy a 0 with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp only [ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne', ite_eq_left h, zero_add,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]

/-- Exact value underlying Lemma 3, including the empty sum. -/
theorem bit_sum (s : Finset ℤ) :
    bit (∑ a ∈ s, (2 : ℝ) ^ a) = if 0 ∈ s then 1 else 0 := by
  let t := s.filter (· < 0)
  let r := ∑ a ∈ t, (2 : ℝ) ^ a
  let q := ∑ a ∈ s, if 0 < a then (2 : ℕ) ^ (a - 1).toNat else 0
  have hr : 0 ≤ r := sum_nonneg (fun _ _ => (zpow_pos (by norm_num) _).le)
  have hr' : r < 1 := by
    simpa [r] using sum_below t 0 (fun _ ha => (mem_filter.mp ha).2)
  have decomp : ∑ a ∈ s, (2 : ℝ) ^ a =
      r + (if (0 : ℤ) ∈ s then 1 else 0) + 2 * (q : ℝ) := by
    rw [sum_congr rfl (fun a _ => split_power a), sum_add_distrib, sum_add_distrib,
      ← sum_filter, sum_ite_eq', ← mul_sum, ← Nat.cast_sum]
  rw [decomp, bit]
  have hq : ⌊(r + (if (0 : ℤ) ∈ s then 1 else 0) + 2 * (q : ℝ)) / 2⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    split <;> constructor <;> linarith
  rw [hq, Int.cast_natCast, add_sub_cancel_right, Int.floor_eq_iff]
  split <;> norm_num <;> constructor <;> linarith

/-- Lemma 3. A finset enforces the distinctness of the integer exponents. -/
theorem lemma3 (s : Finset ℤ) :
    (1 : ℝ) / 2 < (bit (∑ a ∈ s, (2 : ℝ) ^ a) : ℝ) ↔ 0 ∈ s := by
  rw [bit_sum]
  split <;> norm_num [*]


/-- Test the bit at a specified position in a sum of distinct powers of two. -/
theorem read_sum {ι : Type*} (s : Finset ι) (e : ι → ℤ)
    (hn : ∀ i ∈ s, 0 ≤ e i) (hi : Set.InjOn e ↑s) (p : ℤ) :
    (1 : ℝ) / 2 < (bit (((∑ i ∈ s, (2 : ℕ) ^ (e i).toNat : ℕ) : ℝ) *
      (2 : ℝ) ^ (-p)) : ℝ) ↔ ∃ i ∈ s, e i = p := by
  let f := fun i => e i - p
  have hf : Set.InjOn f ↑s := by
    intro i h j k he
    exact hi h k (sub_left_inj.mp he)
  have heq : ((∑ i ∈ s, (2 : ℕ) ^ (e i).toNat : ℕ) : ℝ) * (2 : ℝ) ^ (-p) =
      ∑ a ∈ s.image f, (2 : ℝ) ^ a := by
    rw [sum_image hf, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun i h => ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (hn i h),
      ← zpow_add₀ (by norm_num)]
    rfl
  rw [heq, lemma3, mem_image]
  simp only [f, sub_eq_zero]

/-- Division and remainder on a translated half-open interval (Lemma 2). -/
theorem block {R q : ℕ} {x : ℝ} (h : x - ↑(R * q) ∈ Set.Ico (0 : ℝ) (R : ℝ)) :
    ⌊x / R⌋ = (q : ℤ) ∧ ⌊x⌋ % (R : ℤ) = ⌊x - ↑(R * q)⌋ := by
  obtain ⟨h₀, h₁⟩ := h
  have hr : (0 : ℝ) < R := h₀.trans_lt h₁
  constructor
  · rw [Int.floor_eq_iff, Int.cast_natCast, le_div_iff₀ hr, div_lt_iff₀ hr]
    rw [Nat.cast_mul] at h₀ h₁
    constructor <;> linarith
  · have hl := Int.floor_nonneg.mpr h₀
    have hu : ⌊x - ↑(R * q)⌋ < (R : ℤ) := Int.floor_lt.mpr (by simpa using h₁)
    have hx : ⌊x⌋ = ⌊x - ↑(R * q)⌋ + (R : ℤ) * q := by
      rw [Int.floor_sub_natCast, Nat.cast_mul, sub_add_cancel]
    rw [hx, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hl hu]

end
end Tupper
