module

public import Tupper.Bits
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Base R positions in the binary expansion of the number encoded by (5). -/
@[expose] public section
namespace Tupper
open Finset

variable {n : ℕ}

/-- The colour occupies the units position and the first coordinate has weight R^n. -/
def address (R : ℕ) (v : Fin n → ℤ) (c : ℤ) : ℤ :=
  c + ∑ i, (R : ℤ) ^ (n - i.val) * v i

theorem address_succ (R : ℕ) (v : Fin (n+1) → ℤ) (c : ℤ) :
    address R v c = c + (R : ℤ) * address R (fun i : Fin n => v i.castSucc)
      (v (Fin.last n)) := by
  unfold address
  rw [Fin.sum_univ_castSucc, mul_add, mul_sum, add_comm (∑ _ : Fin n, _)]
  simp only [Fin.val_last, Nat.add_sub_cancel_left, pow_one, Fin.val_castSucc]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [show n + 1 - i.val = n - i.val + 1 by omega, pow_succ', mul_assoc]

theorem address_nonneg {R : ℕ} {v : Fin n → ℤ} {c : ℤ}
    (hv : ∀ i, 0 ≤ v i) (hc : 0 ≤ c) : 0 ≤ address R v c :=
  add_nonneg hc (sum_nonneg fun i _ => mul_nonneg (pow_nonneg (by omega) _) (hv i))

/-- Uniqueness of all n+1 digits, including the colour. -/
theorem address_inj {R : ℕ} {v w : Fin n → ℤ} {c b : ℤ}
    (hv : ∀ i, v i ∈ Set.Ico (0 : ℤ) R) (hw : ∀ i, w i ∈ Set.Ico (0 : ℤ) R)
    (hc : c ∈ Set.Ico (0 : ℤ) R) (hb : b ∈ Set.Ico (0 : ℤ) R)
    (h : address R v c = address R w b) : c = b ∧ v = w := by
  induction n generalizing c b with
  | zero =>
    exact ⟨by simpa [address] using h, Subsingleton.elim _ _⟩
  | succ n ih =>
    rw [address_succ, address_succ R w] at h
    have hcb := congrArg (· % (R : ℤ)) h
    simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hc.1 hc.2,
      Int.emod_eq_of_lt hb.1 hb.2] at hcb
    subst b
    have hr : (R : ℤ) ≠ 0 := ne_of_gt (hc.1.trans_lt hc.2)
    have h' := mul_left_cancel₀ hr (add_left_cancel h)
    obtain ⟨hl, hp⟩ := ih (fun i => hv i.castSucc) (fun i => hw i.castSucc)
      (hv (Fin.last n)) (hw (Fin.last n)) h'
    refine ⟨rfl, funext ?_⟩
    intro i
    exact Fin.lastCases (motive := fun j => v j = w j) hl (fun j => congrFun hp j) i

/-- Integral hypervoxels in the given half-open box. -/
def grid (A : Fin n → ℕ) : Set (Fin n → ℤ) :=
  {v | ∀ i, v i ∈ Set.Ico (0 : ℤ) (A i)}

theorem grid_finite (A : Fin n → ℕ) : (grid A).Finite := by
  refine (Set.finite_Icc (0 : Fin n → ℤ) (fun i => (A i : ℤ))).subset ?_
  intro v h
  exact ⟨fun i => (h i).1, fun i => (h i).2.le⟩

/-- R in Theorem 1. -/
def radix (A : Fin n → ℕ) (m : ℕ) : ℕ := (∑ i, A i) + m

theorem side_lt {A : Fin n → ℕ} {m : ℕ} (hm : 0 < m) (i : Fin n) :
    A i < radix A m := by
  have h : A i ≤ ∑ j, A j := single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact h.trans_lt (Nat.lt_add_of_pos_right hm)

theorem colours_lt {A : Fin (n+1) → ℕ} (ha : ∀ i, 0 < A i) (m : ℕ) :
    m < radix A m := by
  have h : A 0 ≤ ∑ j, A j := single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  exact Nat.lt_add_of_pos_left ((ha 0).trans_le h)

end Tupper
