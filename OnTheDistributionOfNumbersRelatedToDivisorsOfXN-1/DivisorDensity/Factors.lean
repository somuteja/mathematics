module

public import DivisorDensity.Euler
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! Translate the polynomial problem into products of normalized cyclotomic factors. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace DivisorDensity

/-- Membership in S. The input sequence is read only at 1,...,r. -/
def Good (r : ℕ) (a : ℕ → ℤ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ f : ℤ[X], f ∣ X ^ n - 1 ∧ f.coeff 0 = 1 ∧ ∀ i ∈ Ioc 0 r, f.coeff i = a i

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
    ∏ d ∈ n.divisors, normalized d = 1 - X ^ n := by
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

private theorem extract {s : Finset ℕ} (hs : ∀ i ∈ s, 0 < i)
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
        simpa [coeff_mul] using hf
      obtain ⟨t,ht,eq⟩ := ih hpos hq ⟨g,mul_left_cancel₀ p.ne_zero hg⟩
      exact ⟨insert i t, insert_subset_insert i ht, by
        rw [prod_insert (fun b => hi (ht b)), eq]⟩
    · rw [mul_left_comm f] at hg
      obtain ⟨t,ht,eq⟩ := ih hpos hf ⟨q,mul_left_cancel₀ p.ne_zero hg⟩
      exact ⟨t, ht.trans (subset_insert ..), eq⟩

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
  change cut r ((1 - X ^ n : ℤ[X]) : Series) = cut r (block n).val
  simp [block_val hn]

def Realizes (r n : ℕ) (u : (Jet r)ˣ) : Prop :=
  ∃ s ⊆ n.divisors, ∏ d ∈ s, phi r d = u

theorem good_iff {r n : ℕ} {a : ℕ → ℤ} (hn : 0 < n) :
    Good r a n ↔ Realizes r n (project r (series r (exponents r a))) := by
  have he := matches_exponents r a
  constructor
  · rintro ⟨_, f, hd, h0, h⟩
    have dv : f ∣ ∏ d ∈ n.divisors, normalized d := by
      rw [normalized_prod hn, ← neg_sub]
      exact dvd_neg.mpr hd
    obtain ⟨s,hs,rfl⟩ := extract (fun _ => Nat.pos_of_mem_divisors) h0 dv
    refine ⟨s,hs,Units.ext ?_⟩
    rw [phi_prod_val]
    apply cut_eq.mpr
    intro i hi
    rw [coeToPowerSeries.ringHom_apply, coeff_coe]
    by_cases e : i = 0
    · rw [e, h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, series_zero]
    · have hm := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero e, hi⟩
      exact (h i hm).trans (he i hm).symm
  · rintro ⟨s,hs,h⟩
    refine ⟨hn, ∏ d ∈ s, normalized d, ?_, by simp [coeff_zero_prod], ?_⟩
    · rw [← neg_sub, ← normalized_prod hn]
      exact dvd_neg.mpr (prod_dvd_prod_of_subset _ _ _ hs)
    · have eq := congrArg Units.val h
      rw [phi_prod_val] at eq
      intro i hi
      simpa only [coeToPowerSeries.ringHom_apply, coeff_coe] using (cut_eq.mp eq i (mem_Ioc.mp hi).2).trans (he i hi)

end DivisorDensity
