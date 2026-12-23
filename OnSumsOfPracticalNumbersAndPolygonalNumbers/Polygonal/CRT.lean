module

public import Polygonal.Local
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section
namespace Practical
open Nat Finset

variable {s n d m p r : ℕ}

/-- Retain the extra factor of two in the period of the old solution. -/
lemma LocalSum.append (h : LocalSum s n m) (g : LocalSum s n d)
    (hs : 3 < s) (hm : 0 < m) (hd : 0 < d) (hc : Coprime (2*m) d) :
    LocalSum s n (m*d) := by
  obtain ⟨a,b,_,_,hab⟩ := h
  obtain ⟨u,v,_,_,huv⟩ := g
  have join (a u : ℕ) : ∃ x : ℕ, 0 < x ∧ polygon s x ≡ polygon s a [MOD m] ∧
      polygon s x ≡ polygon s u [MOD d] := by
    obtain ⟨x,hx,hx'⟩ := chineseRemainder hc a u
    refine ⟨x+2*m*d,by positivity,polygon_mod hs ?_,polygon_mod_odd hs
      (hc.of_dvd_left (dvd_mul_right ..)).odd_of_left ?_⟩
    · exact (add_modEq_left_iff.mpr (dvd_mul_right ..)).trans hx
    · exact (add_modEq_left_iff.mpr (dvd_mul_left ..)).trans hx'
  obtain ⟨x,hx,ex,ex'⟩ := join a u
  obtain ⟨y,hy,ey,ey'⟩ := join b v
  exact ⟨x,y,hx,hy,(modEq_and_modEq_iff_modEq_mul (hc.of_dvd_left (dvd_mul_left ..))).mp
    ⟨(ex.add ey).trans hab,(ex'.add ey').trans huv⟩⟩

lemma LocalSum.short (h : LocalSum s n m) (hs : 3 < s) (hm : 0 < m) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ 2*m ∧ 0 < y ∧ y ≤ 2*m ∧
      polygon s x + polygon s y ≡ n [MOD m] := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  have reduce (a : ℕ) (ha : 0 < a) :
      ∃ x : ℕ, 0 < x ∧ x ≤ 2*m ∧ polygon s x ≡ polygon s a [MOD m] := by
    refine ⟨(a-1)%(2*m)+1,by omega,mod_lt _ (by omega),polygon_mod hs ?_⟩
    simpa [Nat.sub_add_cancel ha] using (mod_modEq (a-1) (2*m)).add_right 1
  obtain ⟨x,hx,hx',ex⟩ := reduce a ha
  obtain ⟨y,hy,hy',ey⟩ := reduce b hb
  exact ⟨x,y,hx,hx',hy,hy',(ex.add ey).trans e⟩

/-- Here m = (primorial r) p^k is n_{k+1}/2 in the paper, with r
a bound on the primes. First combine 2 and p^(k+1), then all other primes. -/
lemma local_primorial (hs : 3 < s) (hp : Suitable s p) (hr : p ≤ r)
    (hn : 0 < n) (k : ℕ) : LocalSum s n (primorial r*p^k) := by
  obtain ⟨hpp,ho,_,hall⟩ := hp
  have hne : p ≠ 2 := by rw [Nat.odd_iff] at ho; omega
  have h₂ : LocalSum s n 2 := by
    obtain ⟨x,y,hx,hy,e⟩ := lemma_7 n hn hs
    exact ⟨x,y,hx,hy,e x y .rfl .rfl⟩
  let B := 2*p^(k+1)
  have hB : LocalSum s n B := h₂.append (hall _ n (by omega) hn) hs (by decide)
    (pow_pos hpp.pos _) (((coprime_two_left.mpr ho).pow_left 2).pow_right _)
  have expand (t : Finset ℕ) (ht : ∀ q ∈ t, q.Prime ∧ q ≠ 2 ∧ q ≠ p) :
      LocalSum s n (B * ∏ q ∈ t, q) := by
    induction t using Finset.induction_on with
    | empty => simpa using hB
    | @insert q t hq ih =>
      obtain ⟨hq',hq2,hqp⟩ := ht q (mem_insert_self ..)
      have ht' := fun a (ha : a ∈ t) => ht a (mem_insert_of_mem ha)
      have hc := coprime_two_left.mpr (hq'.odd_of_ne_two hq2)
      have hco : Coprime B q := hc.mul_left (((coprime_primes hq' hpp).mpr hqp).symm.pow_left _)
      rw [prod_insert hq, mul_comm q, ← mul_assoc]
      refine (ih ht').append (lemma_6 hq' (hq'.odd_of_ne_two hq2) n hn hs) hs
        (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hpp.pos _))
          (prod_pos fun a ha => (ht' a ha).1.pos)) hq'.pos (hc.mul_left (hco.mul_left ?_))
      apply Coprime.symm
      exact Nat.coprime_prod_right_iff.mpr fun a ha =>
        (coprime_primes hq' (ht' a ha).1).mpr (fun he => hq (he ▸ ha))
  have h2 : 2 ∈ primesLE r := mem_primesLE.mpr ⟨hpp.two_le.trans hr,prime_two⟩
  have hpm : p ∈ (primesLE r).erase 2 := mem_erase.mpr ⟨hne,mem_primesLE.mpr ⟨hr,hpp⟩⟩
  rw [primorial_eq_prod_primesLE, ← mul_prod_erase _ _ h2, ← mul_prod_erase _ _ hpm]
  have E (z : ℕ) : 2*(p*z)*p^k = B*z := by unfold B; rw [pow_succ]; ring
  rw [E]
  apply expand
  intro q hq
  obtain ⟨hqp,hq⟩ := mem_erase.mp hq
  obtain ⟨hq2,hq⟩ := mem_erase.mp hq
  exact ⟨prime_of_mem_primesLE hq,hq2,hqp⟩

end Practical
