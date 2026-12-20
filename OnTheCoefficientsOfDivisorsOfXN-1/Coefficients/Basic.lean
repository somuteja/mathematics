module
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! Truncation at degree r and the Euler coordinates of an arbitrary integer prefix. -/
@[expose] public section
noncomputable section
open Finset PowerSeries
namespace Coefficients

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

/-- Existence of Euler coordinates. Indices outside 1 through r are irrelevant. -/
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

open Polynomial
/-- Change the sign of Φ₁ so all factors have constant term one. -/
def normalized (d : ℕ) : ℤ[X] :=
  if d = 0 then 1 else if d = 1 then -cyclotomic d ℤ else cyclotomic d ℤ

@[simp] theorem normalized_zero (d : ℕ) : (normalized d).coeff 0 = 1 := by
  rcases d with _ | _ | d
  · simp [normalized]
  · simp [normalized, cyclotomic_one]
  · simp [normalized, cyclotomic_coeff_zero ℤ (show 1 < d+2 by omega)]

theorem normalized_prime {d : ℕ} (hd : 0 < d) : Prime (normalized d) := by
  have h := (cyclotomic.irreducible hd).prime
  simp only [normalized, ite_eq_right hd.ne']
  split
  · simpa [Prime] using h
  · exact h

theorem normalized_prod {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, normalized d = 1 - Polynomial.X ^ n := by
  have h := Nat.one_mem_divisors.mpr hn.ne'
  rw [← neg_sub, ← prod_cyclotomic_eq_X_pow_sub_one hn ℤ,
    ← mul_prod_erase _ _ h, ← mul_prod_erase _ (fun i => cyclotomic i ℤ) h]
  have e : ∏ i ∈ n.divisors.erase 1, normalized i =
      ∏ i ∈ n.divisors.erase 1, cyclotomic i ℤ := by
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    simp [normalized, hne, (Nat.pos_of_mem_divisors hm).ne']
  rw [e]
  simp [normalized]
  ring

theorem extract {s : Finset ℕ} (hs : ∀ i ∈ s, 0 < i)
    {f : ℤ[X]} (hf : f.coeff 0 = 1) (hd : f ∣ ∏ i ∈ s, normalized i) :
    ∃ t ⊆ s, f = ∏ i ∈ t, normalized i := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [prod_empty] at hd
    refine ⟨∅, Subset.rfl, ?_⟩
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd)), hf]
    simp
  | @insert i s hi ih =>
    rw [prod_insert hi] at hd
    obtain ⟨g,hg⟩ := hd
    have p := normalized_prime (hs i (mem_insert_self ..))
    have hpos : ∀ j ∈ s, 0 < j := fun j hj => hs j (mem_insert_of_mem hj)
    have dv : normalized i ∣ f * g := hg ▸ dvd_mul_right _ _
    rcases p.dvd_mul.mp dv with ⟨q,rfl⟩ | ⟨q,rfl⟩
    · rw [mul_assoc] at hg
      have hq : q.coeff 0 = 1 := by
        simpa [Polynomial.coeff_mul] using hf
      obtain ⟨t,ht,eq⟩ := ih hpos hq ⟨g,mul_left_cancel₀ p.ne_zero hg⟩
      exact ⟨insert i t, insert_subset_insert i ht, by
        rw [prod_insert (fun b => hi (ht b)), eq]⟩
    · rw [mul_left_comm f] at hg
      obtain ⟨t,ht,eq⟩ := ih hpos hf ⟨q,mul_left_cancel₀ p.ne_zero hg⟩
      exact ⟨t, ht.trans (subset_insert ..), eq⟩

/-- Polynomial reduction modulo X^(r+1). See `jet_eq` for the coefficient criterion. -/
def jet (r : ℕ) : ℤ[X] →+* Jet r := (cut r).comp coeToPowerSeries.ringHom

theorem jet_eq {r : ℕ} {f g : ℤ[X]} :
    jet r f = jet r g ↔ ∀ i ≤ r, f.coeff i = g.coeff i := by
  simpa only [coeff_coe] using! (cut_eq (r := r) (f := (f : Series)) (g := (g : Series)))

def phi (r d : ℕ) : (Jet r)ˣ :=
  ((PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff (normalized d : Series)) by simp)).map (cut r)).unit

theorem phi_val (r d : ℕ) : (phi r d).val = jet r (normalized d) := rfl

theorem phi_prod_val (r : ℕ) (s : Finset ℕ) :
    (∏ d ∈ s, phi r d).val = jet r (∏ d ∈ s, normalized d) := by
  change (Units.coeHom (Jet r)) _ = _
  rw [map_prod, map_prod]
  rfl

theorem phi_prod (r : ℕ) {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, phi r d = project r (block n) := by
  apply Units.ext
  rw [phi_prod_val, normalized_prod hn]
  change cut r ((1 - Polynomial.X ^ n : ℤ[X]) : Series) = cut r (block n).val
  simp [block_val hn]

private theorem expand_one {r p d : ℕ} (hp : r < p) :
    jet r (Polynomial.expand ℤ p (normalized d)) = 1 := by
  rw [← map_one (jet r), jet_eq]
  intro i hi
  rw [Polynomial.coeff_expand (by omega)]
  by_cases h : i = 0
  · simp [h]
  · have hn : ¬p ∣ i := fun e => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) e; omega
    simp [hn, Polynomial.coeff_one, h]

theorem phi_prime {d p r : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hr : r < p)
    (hn : ¬ p ∣ d) : phi r (d*p) = (phi r d)⁻¹ := by
  have h : 1 < d*p := lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_left _ hd)
  have e : normalized (d*p) * normalized d = Polynomial.expand ℤ p (normalized d) := by
    rw [normalized, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [normalized, ite_eq_right hd.ne']
    split <;> simp only [map_neg, cyclotomic_expand_eq_cyclotomic_mul hp hn, mul_neg]
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  rw [Units.val_mul, phi_val, phi_val, ← map_mul, e, expand_one hr]
  rfl

theorem phi_repeated {d p r : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hr : r < p)
    (hn : p ∣ d) : phi r (d*p) = 1 := by
  have h := hp.one_lt.trans_le (Nat.le_of_dvd hd hn)
  have h' := hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hd)
  apply Units.ext
  rw [phi_val]
  have e : normalized (d*p) = Polynomial.expand ℤ p (normalized d) := by
    simp only [normalized, ite_eq_right (show d*p ≠ 0 by omega),
      ite_eq_right h'.ne', ite_eq_right hd.ne', ite_eq_right h.ne',
      cyclotomic_expand_eq_cyclotomic hp hn]
  rw [e, expand_one hr]
  rfl

end Coefficients
