module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Tactic.Ring

/-! Truncation at degree r and the Euler coordinates of an arbitrary integer prefix. -/
@[expose] public section
noncomputable section
open Finset PowerSeries
namespace DivisorDensity

abbrev Series := PowerSeries ℤ
abbrev Jet (r : ℕ) := Series ⧸ Ideal.span ({X ^ (r+1)} : Set Series)
def cut (r : ℕ) : Series →+* Jet r := Ideal.Quotient.mk _

theorem cut_eq {r : ℕ} {f g : Series} :
    cut r f = cut r g ↔ ∀ i ≤ r, coeff i f = coeff i g := by
  rw [cut, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [Nat.lt_succ_iff, map_sub, sub_eq_zero]

def project (r : ℕ) : Seriesˣ →* (Jet r)ˣ := Units.map (cut r).toMonoidHom

def block (i : ℕ) : Seriesˣ :=
  if h : 0 < i then (isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff (1 - X ^ i : Series)) by simp [h.ne'])).unit else 1

theorem block_val {i : ℕ} (hi : 0 < i) : (block i).val = 1 - X ^ i := by
  simp [block, hi]

theorem block_zero (i : ℕ) : constantCoeff (block i).val = 1 := by
  by_cases h : 0 < i
  · simp [block_val h, h.ne']
  · simp [block, h]

def series (r : ℕ) (k : ℕ → ℤ) : Seriesˣ := ∏ i ∈ Ioc 0 r, block i ^ k i

theorem series_succ (r : ℕ) (k : ℕ → ℤ) :
    series (r+1) k = series r k * block (r+1) ^ k (r+1) :=
  prod_Ioc_succ_top (Nat.zero_le r) _

theorem series_congr {r : ℕ} {k l : ℕ → ℤ} (h : ∀ i ∈ Ioc 0 r, k i = l i) :
    series r k = series r l := prod_congr rfl fun i hi => by rw [h i hi]

theorem series_zero (r : ℕ) (k : ℕ → ℤ) : constantCoeff (series r k).val = 1 := by
  let c := Units.map (constantCoeff (R := ℤ)).toMonoidHom
  have hc (i : ℕ) : c (block i) = 1 := Units.ext (block_zero i)
  have H : c (series r k) = 1 := by simp [series, map_prod, map_zpow, hc]
  exact congrArg Units.val H

private theorem change_coeff {i j : ℕ} (hi : 0 < i) (hj : j ≤ i)
    (f : Series) (z : ℤ) :
    coeff j (f * (block i ^ z).val) =
      coeff j f - if j = i then z * coeff 0 f else 0 := by
  have step (k : ℤ) :
      coeff j (f * (block i ^ (k+1)).val) =
        coeff j (f * (block i ^ k).val) - if j = i then coeff 0 f else 0 := by
    have hc : constantCoeff (block i ^ k).val = 1 := by
      let c := Units.map (constantCoeff (R := ℤ)).toMonoidHom
      have h : c (block i) = 1 := Units.ext (block_zero i)
      exact congrArg Units.val (show c (block i ^ k) = 1 by rw [map_zpow, h, one_zpow])
    rw [zpow_add, zpow_one, Units.val_mul, block_val hi, ← mul_assoc,
      mul_sub, mul_one, map_sub, coeff_mul_X_pow']
    rcases hj.eq_or_lt with rfl | h
    · simp [coeff_zero_eq_constantCoeff_apply, hc]
    · simp [h.ne, h.not_ge]
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [step, ih]
    split <;> ring
  | pred k ih =>
    have t := step (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at t
    rw [eq_add_of_sub_eq t.symm]
    split <;> ring

def Matches (r : ℕ) (a k : ℕ → ℤ) : Prop :=
  ∀ i ∈ Ioc 0 r, coeff i (series r k).val = a i

theorem matches_succ (r : ℕ) (a k : ℕ → ℤ) :
    Matches (r+1) a k ↔ Matches r a k ∧
      k (r+1) = coeff (r+1) (series r k).val - a (r+1) := by
  have step (j : ℕ) (hj : j ≤ r+1) :
      coeff j (series (r+1) k).val =
        coeff j (series r k).val - if j = r+1 then k (r+1) else 0 := by
    rw [series_succ, Units.val_mul, change_coeff (Nat.succ_pos _) hj]
    simp [coeff_zero_eq_constantCoeff_apply, series_zero]
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨hp,hl⟩ := mem_Ioc.mp hi
      simpa [step i (by omega), show i ≠ r+1 by omega] using
        h i (mem_Ioc.mpr ⟨hp, by omega⟩)
    · have H := h (r+1) (by simp)
      rw [step _ le_rfl, ite_eq_left rfl] at H
      omega
  · rintro ⟨h,e⟩ i hi
    obtain ⟨hp,hl⟩ := mem_Ioc.mp hi
    rw [step _ hl]
    split
    · subst i
      omega
    · rw [sub_zero]
      exact h i (mem_Ioc.mpr ⟨hp, by omega⟩)

/-- Lemma 3.1, existence. Indices outside 1 through r are irrelevant. -/
theorem exists_exponents (r : ℕ) (a : ℕ → ℤ) : ∃ k, Matches r a k := by
  induction r with
  | zero => exact ⟨0, by simp [Matches]⟩
  | succ r ih =>
    obtain ⟨k,h⟩ := ih
    let l := Function.update k (r+1) (coeff (r+1) (series r k).val - a (r+1))
    have e : series r l = series r k := series_congr fun i hi =>
      Function.update_of_ne (by have := mem_Ioc.mp hi; omega) _ _
    refine ⟨l, (matches_succ ..).mpr ⟨?_, ?_⟩⟩
    · unfold Matches
      rw [e]
      exact h
    · rw [e, show l (r+1) = _ from Function.update_self ..]

/-- Lemma 3.1, uniqueness on the specified interval. -/
theorem unique_exponents {r : ℕ} {a k l : ℕ → ℤ} (hk : Matches r a k)
    (hl : Matches r a l) : ∀ i ∈ Ioc 0 r, k i = l i := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨h,e⟩ := (matches_succ ..).mp hk
    obtain ⟨g,d⟩ := (matches_succ ..).mp hl
    intro i hi
    by_cases he : i = r+1
    · rw [he, e, d, series_congr (ih h g)]
    · exact ih h g i (mem_Ioc.mpr (by have := mem_Ioc.mp hi; omega))

def exponents (r : ℕ) (a : ℕ → ℤ) := (exists_exponents r a).choose
theorem matches_exponents (r : ℕ) (a : ℕ → ℤ) : Matches r a (exponents r a) :=
  (exists_exponents r a).choose_spec

def active (r : ℕ) (a : ℕ → ℤ) := (Ioc 0 r).filter fun i => exponents r a i ≠ 0
def modulus (r : ℕ) (a : ℕ → ℤ) := (active r a).lcm id

theorem modulus_pos (r : ℕ) (a : ℕ → ℤ) : 0 < modulus r a :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ hi =>
    (mem_Ioc.mp (mem_filter.mp hi).1).1.ne')

end DivisorDensity
