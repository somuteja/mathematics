module

public import DivisorDensity.LargePrimes
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Infinite

/-! A fresh prime turns a product into its inverse on a disjoint set of indices.
Consequently the prefixes obtainable with sufficiently many primes form a group. -/
@[expose] public section
noncomputable section
open Finset
namespace DivisorDensity

theorem Realizes.mono {n m r : ℕ} {u : (Jet r)ˣ} (h : Realizes r n u)
    (hd : n ∣ m) (hm : 0 < m) : Realizes r m u := by
  obtain ⟨s,hs,e⟩ := h
  exact ⟨s,hs.trans (Nat.divisors_subset_of_dvd hm.ne' hd),e⟩

theorem good_multiple {r n m : ℕ} {a : ℕ → ℤ} (h : Good r a n)
    (hd : n ∣ m) (hm : 0 < m) : Good r a m :=
  (good_iff hm).mpr (((good_iff h.1).mp h).mono hd hm)

theorem Realizes.combine {n p r : ℕ} {u v : (Jet r)ˣ} (hn : 0 < n)
    (hp : Nat.Prime p) (hr : r < p) (hnd : ¬p ∣ n)
    (hu : Realizes r n u) (hv : Realizes r n v) : Realizes r (n*p) (u*v⁻¹) := by
  obtain ⟨s,hs,rfl⟩ := hu
  obtain ⟨t,ht,rfl⟩ := hv
  have pos := (Nat.mul_pos hn hp.pos).ne'
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact hnd ((dvd_mul_left _ _).trans (Nat.mem_divisors.mp (hs hi)).1)
  refine ⟨s ∪ t.image (· * p), union_subset
    (hs.trans (Nat.divisors_subset_of_dvd pos (dvd_mul_right ..))) ?_, ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp (ht hj)).1 (dvd_refl p), pos⟩
  · rw [prod_union dis, prod_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e),
      ← prod_inv_distrib (s := t) (f := phi r)]
    congr 1
    exact prod_congr rfl fun i hi => phi_prime (Nat.pos_of_mem_divisors (ht hi)) hp hr
      fun h => hnd (h.trans (Nat.mem_divisors.mp (ht hi)).1)

private def admissible (r L : ℕ) (p : ℕ) := p.Prime ∧ r < p ∧ ¬p ∣ L

private theorem base_pos {r L : ℕ} {s : Finset ℕ} (hL : 0 < L)
    (hs : ∀ p ∈ s, admissible r L p) : 0 < L * ∏ p ∈ s, p :=
  Nat.mul_pos hL (prod_pos fun p hp => (hs p hp).1.pos)

private def attainable (r L : ℕ) (hL : 0 < L) : Subgroup (Jet r)ˣ :=
  Subgroup.ofDiv {u | ∃ k : ℕ, ∀ s : Finset ℕ, k ≤ s.card →
    (∀ p ∈ s, admissible r L p) → Realizes r (L * ∏ p ∈ s, p) u}
    ⟨1, 0, fun _ _ _ => ⟨∅, empty_subset _, prod_empty⟩⟩ (by
      rintro u ⟨a,ha⟩ v ⟨b,hb⟩
      refine ⟨max a b + 1, ?_⟩
      intro s hk hs
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < s.card by omega)
      let t := s.erase p
      have ht : ∀ q ∈ t, admissible r L q := fun q h => hs q (mem_erase.mp h).2
      have tc : t.card = s.card - 1 := card_erase_of_mem hp
      obtain ⟨pr,gt,ndL⟩ := hs p hp
      have nd : ¬ p ∣ L * ∏ q ∈ t, q := by
        rw [pr.dvd_mul]
        rintro (dv | dv)
        · exact ndL dv
        · obtain ⟨q,hq,h⟩ := (pr.prime.dvd_finsetProd_iff _).mp dv
          exact (mem_erase.mp hq).1 (((ht q hq).1.dvd_iff_eq pr.ne_one).mp h)
      rw [← prod_erase_mul _ _ hp, ← mul_assoc]
      exact Realizes.combine (base_pos hL ht) pr gt nd
        (ha t (by omega) ht) (hb t (by omega) ht))

theorem large_not_dvd {r p : ℕ} (a : ℕ → ℤ) (hp : p.Prime) (hr : r < p) :
    ¬p ∣ modulus r a := by
  have dv : modulus r a ∣ ∏ i ∈ active r a, i :=
    Finset.lcm_dvd fun i hi => dvd_prod_of_mem id hi
  intro h
  obtain ⟨i,hi,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp (h.trans dv)
  obtain ⟨pos,le⟩ := mem_Ioc.mp (mem_filter.mp hi).1
  exact hr.not_ge ((Nat.le_of_dvd pos hd).trans le)

/-- Uniform form of Lemma 3.5. Every sufficiently large family works. -/
theorem uniform (r : ℕ) (a : ℕ → ℤ) :
    ∃ k : ℕ, ∀ s : Finset ℕ, k ≤ s.card →
      (∀ p ∈ s, p.Prime ∧ r < p) →
        Good r a (modulus r a * ∏ p ∈ s, p) := by
  have hL := modulus_pos r a
  have H : project r (series r (exponents r a)) ∈ attainable r (modulus r a) hL := by
    rw [series, map_prod]
    refine (attainable r _ hL).prod_mem (f := fun i => project r (block i ^ exponents r a i))
      (t := Ioc 0 r) ?_
    intro i hi
    rw [map_zpow]
    by_cases hz : exponents r a i = 0
    · rw [hz, zpow_zero]
      exact Subgroup.one_mem _
    apply Subgroup.zpow_mem
    have dvd : i ∣ modulus r a := Finset.dvd_lcm (f := id) (mem_filter.mpr ⟨hi,hz⟩)
    refine ⟨0, fun s _ hs => ?_⟩
    exact Realizes.mono ⟨i.divisors, Subset.rfl, phi_prod r (mem_Ioc.mp hi).1⟩
      (dvd.trans (dvd_mul_right ..)) (base_pos hL hs)
  obtain ⟨k,hk⟩ := H
  refine ⟨k, fun s hs h => ?_⟩
  have had : ∀ p ∈ s, admissible r (modulus r a) p := fun p hp =>
    ⟨(h p hp).1, (h p hp).2, large_not_dvd a (h p hp).1 (h p hp).2⟩
  exact (good_iff (base_pos hL had)).mpr (hk s hs had)

theorem exists_primes (r : ℕ) (a : ℕ → ℤ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ r < p) ∧
      Good r a (modulus r a * ∏ p ∈ s, p) := by
  obtain ⟨k,hk⟩ := uniform r a
  have inf : {p : ℕ | p.Prime ∧ r < p}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max n r + 1)
    exact ⟨p,⟨pr,by omega⟩,by omega⟩
  obtain ⟨s,hs,e⟩ := inf.exists_subset_card_eq k
  exact ⟨s,fun _ => @hs _,
    hk s e.ge (fun _ => @hs _)⟩

/-- Among the multiples of L, only integers with bounded ω can be missing. -/
theorem sufficient (r : ℕ) (a : ℕ → ℤ) :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → modulus r a ∣ n → K ≤ n.primeFactors.card → Good r a n := by
  obtain ⟨k,hk⟩ := uniform r a
  refine ⟨k+r+1, ?_⟩
  intro n hn hd hw
  let s := n.primeFactors.filter fun p => r < p
  have hsmall : (n.primeFactors.filter fun p => ¬r < p).card ≤ r+1 := by
    rw [← card_range (r+1)]
    exact card_le_card fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
  have hcard : k ≤ s.card := by
    have := card_filter_add_card_filter_not (s := n.primeFactors) (fun p => r < p)
    unfold s
    omega
  have hs : ∀ p ∈ s, p.Prime ∧ r < p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  apply good_multiple (hk s hcard hs) _ hn
  have cop : (modulus r a).Coprime (∏ p ∈ s, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨pr,h⟩ := hs p hp
    exact (pr.coprime_iff_not_dvd.mpr (large_not_dvd a pr h)).symm
  exact cop.mul_dvd_of_dvd_of_dvd hd
    ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))

end DivisorDensity
