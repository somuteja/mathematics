module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PowModTotient
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Counting incidences between p and q

We count p in (x/2,x] and primes q dividing p+1 in (x^u,x^v].
The strict inequalities 3u > 1 and u+α > 1 absorb the endpoint p+1 ≤ x+1.
-/

@[expose] public section
open Finset Filter Real
open scoped Classical
noncomputable section
namespace ShiftedPrimes

def primes (x : ℝ) : Finset ℕ := (Ioc 0 ⌊x⌋₊).filter Nat.Prime

def smooth (a b : ℕ) (x y : ℝ) : Finset ℕ :=
  (primes x).filter fun p => x/2 ≤ p ∧ p ≡ b [MOD a] ∧
    ∀ r : ℕ, r.Prime → r ∣ p+1 → (r : ℝ) ≤ y

def window (x u v : ℝ) : Finset ℕ := primes (x^v) \ primes (x^u)

def part (m d : ℕ) (x : ℝ) := (primes x).filter fun p => p % m = d % m

theorem mem_primes {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ primes x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  simp only [primes, mem_filter, mem_Ioc, Nat.le_floor_iff hx]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

theorem mem_window {x u v : ℝ} (hx : 0 ≤ x) {q : ℕ} :
    q ∈ window x u v ↔ q.Prime ∧ x^u < q ∧ (q : ℝ) ≤ x^v := by
  rw [window, Finset.mem_sdiff, mem_primes (Real.rpow_nonneg hx v), mem_primes (Real.rpow_nonneg hx u)]
  exact ⟨fun h => ⟨h.1.1,lt_of_not_ge (fun he => h.2 ⟨h.1.1,he⟩),h.1.2⟩,
    fun h => ⟨⟨h.1,h.2.2⟩,fun he => h.2.1.not_ge he.2⟩⟩

def residue (a b q : ℕ) : ℕ :=
  if h : a.Coprime q then (Nat.chineseRemainder h b (q-1)).val else 0

theorem residue_spec {a b q : ℕ} (h : a.Coprime q) (hb : b.Coprime a) (hq : 0 < q) :
    (residue a b q).Coprime (a*q) ∧ residue a b q ≡ b [MOD a] ∧ q ∣ residue a b q + 1 := by
  rw [residue,dif_pos h]
  obtain ⟨d, hd, hd'⟩ := Nat.chineseRemainder h b (q-1)
  have hc : d.Coprime a := hd.gcd_eq.trans hb
  have hc' : d.Coprime q :=
    hd'.gcd_eq.trans ((Nat.coprime_self_sub_left hq).mpr (Nat.coprime_one_left q))
  refine ⟨hc.mul_right hc',hd,?_⟩
  have he := hd'.add_right 1
  rw [Nat.sub_add_cancel hq] at he
  exact (he.dvd_iff (dvd_refl q)).mpr (dvd_refl q)

private theorem two_bound {x u v : ℝ} (hx : 0 < x) (hu : x+1 < x^(3*u))
    {p : ℕ} (hp : (p : ℝ) ≤ x) :
    ((window x u v).filter fun q => q ∣ p+1).card ≤ 2 := by
  by_contra! h
  obtain ⟨r,hr,s,hs,t,ht,hrs,hrt,hst⟩ := two_lt_card.mp h
  obtain ⟨hr,hd⟩ := mem_filter.mp hr
  obtain ⟨hs,he⟩ := mem_filter.mp hs
  obtain ⟨ht,hf⟩ := mem_filter.mp ht
  obtain ⟨pr,lr,_⟩ := (mem_window hx.le).mp hr
  obtain ⟨ps,ls,_⟩ := (mem_window hx.le).mp hs
  obtain ⟨pt,lt,_⟩ := (mem_window hx.le).mp ht
  have hc := ((Nat.coprime_primes pr pt).mpr hrt).mul_left ((Nat.coprime_primes ps pt).mpr hst)
  have hdv := hc.mul_dvd_of_dvd_of_dvd
    (((Nat.coprime_primes pr ps).mpr hrs).mul_dvd_of_dvd_of_dvd hd he) hf
  have hl : (r : ℝ)*s*t ≤ p+1 := by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos p) hdv
  rw [show 3*u = u+u+u by ring, Real.rpow_add hx, Real.rpow_add hx] at hu
  have hle : x^u * x^u * x^u ≤ (r : ℝ)*s*t := by gcongr
  linarith

theorem incidence {a b : ℕ} (ha : 0 < a) (hb : b.Coprime a) {x u v α : ℝ}
    (hx : 1 ≤ x) (ha' : (a : ℝ) ≤ x^u) (hv : v ≤ α)
    (hu : x+1 < x^(3*u)) (hα : x+1 < x^(u+α)) :
    ∑ q ∈ window x u v, ((part (a*q) (residue a b q) x).card : ℝ) -
        (∑ q ∈ window x u v, ((part (a*q) (residue a b q) (x/2)).card : ℝ)) ≤
      2 * (smooth a b x (x^α)).card := by
  let P := smooth a b x (x^α)
  have hx' : 0 < x := by linarith
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ window x u v, ∑ p ∈ P, if q ∣ p+1 then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro q hq
      rw [sum_boole]
      obtain ⟨pq,lq,uq⟩ := (mem_window hx'.le).mp hq
      have hc := (pq.coprime_iff_not_dvd.mpr fun h =>
        (Nat.cast_lt.mp (ha'.trans_lt lq)).not_ge (Nat.le_of_dvd ha h)).symm
      obtain ⟨_,hr,hd⟩ := residue_spec hc hb pq.pos
      rw [sub_le_iff_le_add]
      norm_cast
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro p hp
      obtain ⟨hpp,he⟩ := mem_filter.mp hp
      obtain ⟨pp,hpx⟩ := (mem_primes hx'.le).mp hpp
      by_cases hsmall : (p : ℝ) ≤ x/2
      · exact mem_union_right _ (mem_filter.mpr
          ⟨(mem_primes (by positivity)).mpr ⟨pp,hsmall⟩,he⟩)
      have hcon : p ≡ residue a b q [MOD a*q] := he
      have hdiv := ((hcon.add_right 1).dvd_iff (dvd_mul_left q a)).mpr hd
      refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hpp,(not_le.mp hsmall).le,
        (hcon.of_dvd (dvd_mul_right a q)).trans hr,?_⟩,hdiv⟩)
      intro r hpr hdr
      obtain ⟨n,hn⟩ := hdiv
      rw [hn] at hdr
      rcases hpr.dvd_mul.mp hdr with hrq | hrn
      · exact (Nat.cast_le.mpr (Nat.le_of_dvd pq.pos hrq)).trans
          (uq.trans (Real.rpow_le_rpow_of_exponent_le hx hv))
      have hn' : n ≠ 0 := by intro h; simp [h] at hn
      have heq : (p : ℝ) + 1 = q * (n : ℝ) := by exact_mod_cast hn
      refine (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hrn)).trans ?_
      rw [Real.rpow_add hx'] at hα
      apply le_of_mul_le_mul_left _ (show 0 < (q : ℝ) by exact_mod_cast pq.pos)
      linarith [mul_le_mul_of_nonneg_right lq.le (Real.rpow_nonneg hx'.le α)]
    _ = ∑ p ∈ P, (((window x u v).filter fun q => q ∣ p+1).card : ℝ) := by
      rw [sum_comm]
      simp only [sum_boole]
    _ ≤ ∑ _p ∈ P, (2 : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact_mod_cast two_bound (v := v) hx' hu ((mem_primes hx'.le).mp (mem_filter.mp hp).1).2
    _ = _ := by simp [P,mul_comm]

end ShiftedPrimes
