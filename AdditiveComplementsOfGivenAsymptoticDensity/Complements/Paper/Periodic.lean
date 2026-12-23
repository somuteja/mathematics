module

public import Complements.Density

/-! Section 4, Case A. The periodic set with residues 0,...,m−2,m. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Complements.Paper

def H (m : ℕ) : Set ℕ := {x | x ≤ m ∧ x + 1 ≠ m}

theorem H_add {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) : H a + H b = H (a+b) := by
  ext x
  rw [Set.mem_add]
  simp only [H, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, s, hs, e⟩
    omega
  · intro hx
    by_cases h : a ≤ x
    · exact ⟨a, by omega, x-a, by omega, by omega⟩
    by_cases he : x+1 = a
    · exact ⟨a-2, by omega, 1, by omega, by omega⟩
    exact ⟨x, by omega, 0, by omega, rfl⟩

/-- Exactly one missing integer, jm−1, in the interval [0,jm]. -/
theorem H_sumset {m j : ℕ} (hm : 3 ≤ m) (hj : 1 ≤ j) : j • H m = H (j*m) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h : m ≤ j*m := Nat.le_mul_of_pos_left m hj
    rw [succ_nsmul, ih, H_add (hm.trans h) hm, Nat.succ_mul]

def periodic (p : ℕ) (S : Set ℕ) : Set ℕ :=
  {x | ∃ q : ℕ, ∃ r ∈ S, p*q + r = x}

theorem periodic_add (p : ℕ) (S T : Set ℕ) :
    periodic p S + periodic p T = periodic p (S + T) := by
  ext x
  rw [Set.mem_add]
  constructor
  · rintro ⟨_, ⟨q, r, hr, rfl⟩, _, ⟨u, s, hs, rfl⟩, rfl⟩
    exact ⟨q+u, r+s, Set.mem_add.mpr ⟨r, hr, s, hs, rfl⟩, by ring⟩
  · rintro ⟨q, y, hy, rfl⟩
    obtain ⟨r, hr, s, hs, rfl⟩ := Set.mem_add.mp hy
    exact ⟨p*q+r, ⟨q, r, hr, rfl⟩, s, ⟨0, s, hs, by simp⟩, by ring⟩

theorem periodic_sumset (p : ℕ) (S : Set ℕ) {j : ℕ} (hj : 1 ≤ j) :
    j • periodic p S = periodic p (j • S) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j _ ih => rw [succ_nsmul, ih, periodic_add, succ_nsmul]

theorem periodic_mod {m p : ℕ} (h : m < p) (x : ℕ) :
    x ∈ periodic p (H m) ↔ x % p ∈ H m := by
  constructor
  · rintro ⟨q, r, hr, rfl⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt hr.1 h)]
    exact hr
  · intro hx
    exact ⟨x/p, x%p, hx, by rw [add_comm, Nat.mod_add_div]⟩

/-- Counting the positive representatives replaces the residue zero by p. -/
theorem one_period {m p : ℕ} (hm : 3 ≤ m) (h : m < p) :
    count (periodic p (H m)) p = m := by
  rw [count_eq_card]
  have he : (Icc 1 p).filter (· ∈ periodic p (H m)) =
      insert p ((Icc 1 m).erase (m-1)) := by
    ext x
    rw [mem_filter, periodic_mod h]
    simp only [mem_Icc, H, Set.mem_ofPred_eq,
      mem_insert, mem_erase]
    by_cases hx : x = p
    · rw [hx, Nat.mod_self]
      omega
    by_cases hl : x < p
    · rw [Nat.mod_eq_of_lt hl]
      omega
    omega
  rw [he, card_insert_of_notMem (by simp; omega),
    card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]
  congr 1
  omega

theorem density_periodic {m p : ℕ} (hm : 3 ≤ m) (h : m < p) :
    HasDensity (periodic p (H m)) ((m : ℝ) / p) := by
  let S := periodic p (H m)
  have hstep (n : ℕ) : count S (p+n) = m + count S n := by
    unfold count
    rw [sum_range_add]
    have he : count S p = m := one_period hm h
    unfold count at he
    rw [he]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hi : p+i+1 ∈ S ↔ i+1 ∈ S := by
      rw [periodic_mod h, periodic_mod h, add_assoc, add_comm p, Nat.add_mod_right]
    simp only [hi]
  have hq (q r : ℕ) : count S (p*q+r) = (m : ℝ)*q + count S r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm (p*q) p, add_assoc, hstep, ih, Nat.cast_succ]
      ring
  have hp : 0 < p := by omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply density_of_bounded_error (C := p)
  intro n
  let r := n % p
  let q := n / p
  have hr : r < p := Nat.mod_lt n hp
  have he : n = p*q+r := by rw [add_comm]; exact (Nat.mod_add_div _ _).symm
  have hb := count_step S (Nat.zero_le r)
  simp only [count_zero, Nat.cast_zero] at hb
  have hd : (m : ℝ) / p ≤ 1 := (div_le_one hp').mpr (by exact_mod_cast h.le)
  have hr' : (r : ℝ) < p := by exact_mod_cast hr
  have ht : (m : ℝ) / p * ↑(p*q+r) = (m : ℝ)*q + m / (p : ℝ) * r := by
    push_cast
    field_simp
  rw [he, hq, ht]
  constructor <;> linarith [hb.1, hb.2,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) r),
    show 0 ≤ (m : ℝ) / p * r by positivity]

theorem rational_case {m n k : ℕ} (hm : 3 ≤ m) (hmn : m < n) (hk : 2 ≤ k)
    (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    HasDensity (j • periodic (n*k) (H m)) (j * ((m : ℝ)/n) / k) := by
  have h : j*m < n*k := by
    rw [mul_comm n k]
    exact (Nat.mul_le_mul_right m hjk).trans_lt (Nat.mul_lt_mul_of_pos_left hmn (by omega))
  rw [periodic_sumset _ _ hj, H_sumset hm hj]
  have h₃ : 3 ≤ j*m := hm.trans (Nat.le_mul_of_pos_left _ hj)
  convert density_periodic h₃ h using 1
  push_cast
  ring

end Complements.Paper
