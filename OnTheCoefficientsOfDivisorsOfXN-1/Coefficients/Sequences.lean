module
public import Coefficients.Basic

/-! Realizing arbitrary prefixes with all factor indices above a prescribed bound. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace Coefficients

def product (s : Finset ℕ) := ∏ d ∈ s, cyclotomic d ℤ

theorem product_dvd {s : Finset ℕ} (hs : ∀ i ∈ s, 0 < i) :
    ∃ l : ℕ, 0 < l ∧ product s ∣ X ^ l - 1 := by
  have h : 0 < ∏ i ∈ s, i := prod_pos hs
  refine ⟨_, h, ?_⟩
  rw [← prod_cyclotomic_eq_X_pow_sub_one h ℤ]
  exact prod_dvd_prod_of_subset _ _ _ fun i hi =>
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem id hi,h.ne'⟩

theorem product_rel {s t : Finset ℕ} (hs : ∀ i ∈ s, 0 < i) (ht : ∀ i ∈ t, 0 < i)
    (h : Disjoint s t) : IsRelPrime (product s) (product t) := by
  refine IsRelPrime.prod_left fun i hi => IsRelPrime.prod_right fun j hj => ?_
  rw [(cyclotomic.irreducible (hs i hi)).isRelPrime_iff_not_dvd,
    (cyclotomic.irreducible (hs i hi)).dvd_irreducible_iff_associated
      (cyclotomic.irreducible (ht j hj))]
  intro e
  have he := cyclotomic_injective
    (eq_of_monic_of_associated (cyclotomic.monic i ℤ) (cyclotomic.monic j ℤ) e)
  exact disjoint_left.mp h hi (he.symm ▸ hj)

private theorem lift_inv {r : ℕ} (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i) (b : ℕ) :
    ∃ t : Finset ℕ, (∀ i ∈ t, b < i) ∧
      ∏ i ∈ t, phi r i = (∏ i ∈ s, phi r i)⁻¹ := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max (max b r) (s.sup id) + 1)
  refine ⟨s.image (· * p), ?_, ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact lt_of_lt_of_le (by omega : b < p) (Nat.le_mul_of_pos_left _ (hs j hj))
  rw [prod_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pr.pos e),
    ← prod_inv_distrib (s := s) (f := phi r)]
  refine prod_congr rfl fun i hi => phi_prime (hs i hi) pr (by omega) ?_
  intro dv
  have : p ≤ s.sup id := (Nat.le_of_dvd (hs i hi) dv).trans (le_sup (f := id) hi)
  omega

private def attainable (r : ℕ) : Subgroup (Jet r)ˣ :=
  Subgroup.ofDiv {u | ∀ b : ℕ, ∃ s : Finset ℕ, (∀ i ∈ s, b < i) ∧ ∏ i ∈ s, phi r i = u}
    ⟨1, fun _ => ⟨∅, by simp⟩⟩ (by
      intro u hu v hv b
      obtain ⟨s,hs,e⟩ := hu b
      obtain ⟨t,ht,g⟩ := hv 0
      obtain ⟨w,hw,f⟩ := lift_inv (r := r) t ht (max b (s.sup id))
      have dis : Disjoint s w := disjoint_left.mpr fun i hi h =>
        (not_lt_of_ge (le_sup (f := id) hi : i ≤ s.sup id)) ((le_max_right ..).trans_lt (hw i h))
      refine ⟨s ∪ w, fun i hi => (mem_union.mp hi).elim (hs i)
        (fun h => (le_max_left ..).trans_lt (hw i h)), ?_⟩
      rw [prod_union dis, e, f, g])

theorem fresh_prefix (r : ℕ) (a : ℕ → ℤ) (b : ℕ) :
    ∃ s : Finset ℕ, (∀ i ∈ s, max b 1 < i) ∧ (product s).coeff 0 = 1 ∧
      ∀ i ∈ Ioc 0 r, (product s).coeff i = a i := by
  obtain ⟨k,hk⟩ := exists_exponents r a
  have H : project r (series r k) ∈ attainable r := by
    rw [series, map_prod]
    refine (attainable r).prod_mem (f := fun i => project r (block i ^ k i)) (t := Ioc 0 r) fun i hi => ?_
    rw [map_zpow]
    apply Subgroup.zpow_mem
    rw [← phi_prod r (mem_Ioc.mp hi).1]
    intro c
    obtain ⟨t,ht,et⟩ := lift_inv (r := r) i.divisors (fun _ => Nat.pos_of_mem_divisors) 0
    obtain ⟨s,hs,e⟩ := lift_inv (r := r) t ht c
    exact ⟨s,hs,by rw [e, et, inv_inv]⟩
  obtain ⟨s,hs,e⟩ := H (max b 1)
  have eq : product s = ∏ i ∈ s, normalized i := by
    refine prod_congr rfl fun i hi => ?_
    have := hs i hi
    simp [normalized, show i ≠ 0 by omega, show i ≠ 1 by omega]
  refine ⟨s,hs,by simp [eq, coeff_zero_prod], ?_⟩
  have g := congrArg Units.val e
  rw [phi_prod_val, ← eq] at g
  intro i hi
  simpa only [coeToPowerSeries.ringHom_apply, coeff_coe] using
    (cut_eq.mp g i (mem_Ioc.mp hi).2).trans (hk i hi)

/-- Theorem 2.4, with constant coefficient one and degree at least r. -/
theorem theorem_2_4 (r : ℕ) (a : ℕ → ℤ) :
    ∃ (l : ℕ) (f : ℤ[X]), 0 < l ∧ f ∣ X ^ l - 1 ∧ f.coeff 0 = 1 ∧
      r ≤ f.natDegree ∧ ∀ i ∈ Ioc 0 r, f.coeff i = a i := by
  obtain ⟨s,hs,h0,h⟩ := fresh_prefix (r+1) (Function.update a (r+1) 1) 0
  obtain ⟨l,hl,hd⟩ := product_dvd (s := s) fun i hi => by have := hs i hi; omega
  refine ⟨l,_,hl,hd,h0,?_,fun i hi => ?_⟩
  · have e := h (r+1) (by simp)
    by_contra! lt
    simp [coeff_eq_zero_of_natDegree_lt (by omega : (product s).natDegree < r+1)] at e
  · have := mem_Ioc.mp hi
    simpa [show i ≠ r+1 by omega] using h i (mem_Ioc.mpr ⟨this.1,by omega⟩)

/-- In particular every fixed positive coefficient ranges over all integers. -/
theorem coefficient_surjective {r : ℕ} (hr : 0 < r) (z : ℤ) :
    ∃ (l : ℕ) (f : ℤ[X]), 0 < l ∧ f ∣ X ^ l - 1 ∧ f.coeff r = z := by
  obtain ⟨l,f,hl,hd,_,_,h⟩ := theorem_2_4 r (fun _ => z)
  exact ⟨l,f,hl,hd,h r (mem_Ioc.mpr ⟨hr,le_rfl⟩)⟩

/-- Lemma 3.1. Even and odd indices encode the two families. -/
theorem lemma_3_1 (n : ℕ) (hn : 0 < n) :
    ∃ f : ℕ → ℤ[X], Pairwise (fun i j => IsRelPrime (f i) (f j)) ∧
      ∀ m, (∃ l : ℕ, 0 < l ∧ f m ∣ X ^ l - 1) ∧
        jet n (f m) = jet n (if Even m then 1 - X ^ n else 1 + X ^ n) := by
  let g (m : ℕ) : ℤ[X] := if Even m then 1 - X ^ n else 1 + X ^ n
  choose s hs hz ha using fun m b => fresh_prefix n (g m).coeff b
  let b : ℕ → ℕ := Nat.rec 0 fun m c => max c ((s m c).sup id)
  have mono : Monotone b := monotone_nat_of_le_succ (fun _ => le_max_left ..)
  let t m := s m (b m)
  have pos (m) (i) (hi : i ∈ t m) : 0 < i := by have := hs m (b m) i hi; omega
  have rel (i j : ℕ) (h : i < j) : IsRelPrime (product (t i)) (product (t j)) := by
    refine product_rel (pos i) (pos j) (disjoint_left.mpr fun k hk h' => ?_)
    have a : k ≤ b (i+1) := (le_sup (f := id) hk : k ≤ (t i).sup id).trans (le_max_right ..)
    have := (a.trans (mono h)).trans (le_max_left (b j) 1)
    exact this.not_gt (hs j (b j) k h')
  refine ⟨fun i => product (t i), fun i j h => h.lt_or_gt.elim (rel i j)
    (fun l => (rel j i l).symm), fun m => ⟨product_dvd (pos m), jet_eq.mpr ?_⟩⟩
  intro i hi
  rcases i.eq_zero_or_pos with rfl | hp
  · change (product (s m (b m))).coeff 0 = (g m).coeff 0
    rw [hz]
    simp [g, apply_ite (fun p : ℤ[X] => p.coeff 0), coeff_X_pow, hn.ne]
  · exact ha m (b m) i (mem_Ioc.mpr ⟨hp,hi⟩)

end Coefficients
