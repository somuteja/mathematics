module

import Mathlib.Algebra.Order.Floor.Semifield
public import DivisorDensity.Sufficient
public import DivisorDensity.Counting

/-! The counting theorem and its natural density consequence. -/
@[expose] public section
noncomputable section
open Finset Real Filter Asymptotics
open scoped Topology Classical
namespace DivisorDensity

/-- Positive integers n ≤ x satisfying the prescribed coefficient conditions. -/
def countGood (r : ℕ) (a : ℕ → ℤ) (x : ℝ) : ℕ :=
  ((Ioc 0 ⌊x⌋₊).filter (Good r a)).card

theorem sandwich (r : ℕ) (a : ℕ → ℤ) :
    ∃ k : ℕ, ∀ x : ℝ, countGood r a x ≤ ⌊x / modulus r a⌋₊ ∧
      ⌊x / modulus r a⌋₊ ≤ countGood r a x + (few ⌊x⌋₊ k).card := by
  obtain ⟨k,h⟩ := sufficient r a
  refine ⟨k,fun x => ?_⟩
  let s := (Ioc 0 ⌊x⌋₊).filter (Good r a)
  let t := (range ⌊x⌋₊.succ).filter fun n => n ≠ 0 ∧ modulus r a ∣ n
  have ht : ⌊x / modulus r a⌋₊ = t.card := by
    rw [Nat.floor_div_natCast, ← Nat.card_multiples']
  rw [ht]
  constructor
  · refine card_le_card (show s ⊆ t from ?_)
    intro n hn
    obtain ⟨hm,hg⟩ := mem_filter.mp hn
    obtain ⟨hp,hl⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp.ne',modulus_dvd hg⟩
  · refine le_trans (card_le_card (show t ⊆ s ∪ few ⌊x⌋₊ k from ?_)) (card_union_le ..)
    intro n hn
    obtain ⟨hm,hp,dv⟩ := mem_filter.mp hn
    have le := Nat.le_of_lt_succ (mem_range.mp hm)
    have pos := Nat.pos_of_ne_zero hp
    rcases le_total k n.primeFactors.card with hk | hk
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,le⟩,h n pos dv hk⟩)
    · exact mem_union_right _ (mem_few.mpr ⟨⟨pos,le⟩,hk⟩)

/-- Theorem 3.6. The main coefficient is the reciprocal of the lcm of
the nonzero Euler indices, including the empty-lcm convention. -/
theorem theorem_3_6 (r : ℕ) (a : ℕ → ℤ) :
    ∃ k : ℕ, (fun x : ℝ => (countGood r a x : ℝ) - x / modulus r a)
      =O[atTop] (fun x => x * (log (log x))^k / log x) := by
  obtain ⟨k,h⟩ := sandwich r a
  refine ⟨k, isBigO_iff.mpr ⟨1 + (log 4 + 5) * 27^k, ?_⟩⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1)] with x hx hl
  change 1 ≤ log (log x) at hl
  have hx0 : 0 < x := by linarith
  have hlog := log_pos (show 1 < x by linarith)
  have hll : 0 < log (log x) := by linarith
  obtain ⟨hu,hd⟩ := h x
  have hu' : (countGood r a x : ℝ) ≤ x / modulus r a :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))
  have hd' : x / modulus r a - 1 ≤ (countGood r a x : ℝ) + (few ⌊x⌋₊ k).card :=
    (Nat.sub_one_lt_floor _).le.trans (by exact_mod_cast hd)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hu'),
    abs_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ hlog]
  have h1 : log x ≤ x * log (log x) ^ k :=
    (log_le_self hx0.le).trans (le_mul_of_one_le_right hx0.le (one_le_pow₀ hl))
  calc
    _ ≤ (1 + ((few ⌊x⌋₊ k).card : ℝ)) * log x :=
      mul_le_mul_of_nonneg_right (by linarith) hlog.le
    _ = log x + ((few ⌊x⌋₊ k).card : ℝ) * log x := by ring
    _ ≤ x * log (log x) ^ k + (log 4 + 5) * x * (27 * log (log x)) ^ k :=
      add_le_add h1 (few_bound hx hl k)
    _ = _ := by rw [mul_pow]; ring

/-- The limiting proportion for a real cutoff. -/
theorem density (r : ℕ) (a : ℕ → ℤ) :
    Tendsto (fun x : ℝ => (countGood r a x : ℝ) / x) atTop
      (𝓝 (1 / (modulus r a : ℝ))) := by
  obtain ⟨k,h⟩ := theorem_3_6 r a
  have small : (fun x : ℝ => x * log (log x)^k / log x) =o[atTop] (fun x => x) := by
    apply (isLittleO_iff_tendsto (fun x hx => by simp [hx])).mpr
    have H := (isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero.comp tendsto_log_atTop
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change log (log x) ^ k / log x = x * log (log x) ^ k / log x / x
    rw [div_right_comm, mul_div_cancel_left₀ _ hx.ne']
  have lim := (h.trans_isLittleO small).tendsto_div_nhds_zero
  have res := lim.add_const (1 / (modulus r a : ℝ))
  rw [zero_add] at res
  refine res.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [sub_div, div_right_comm x, div_self hx.ne', sub_add_cancel]

/-- Natural density along positive integer cutoffs. -/
theorem natural_density (r : ℕ) (a : ℕ → ℤ) :
    Tendsto (fun N : ℕ => (countGood r a N : ℝ) / N) atTop
      (𝓝 (1 / (modulus r a : ℝ))) :=
  (density r a).comp tendsto_natCast_atTop_atTop

end DivisorDensity
