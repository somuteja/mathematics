module

public import Results.Initial

@[expose] public section

namespace Practical
open Nat Finset

variable {a b c d m r : ℕ}

lemma Root.short (h : Root (Q a b c) d) (hd : 0 < d) :
    ∃ n : ℕ, 0 < n ∧ n ≤ d ∧ d ∣ Q a b c n := by
  obtain ⟨x,hx,he⟩ := h
  have hl := Nat.mod_lt (x-1) hd
  have hm := (mod_modEq (x-1) d).add_right 1
  rw [Nat.sub_add_cancel hx] at hm
  exact ⟨_,Nat.succ_pos _,hl,((Q_mod hm).dvd_iff (dvd_refl _)).mpr he⟩

lemma Root.mul (h : Root (Q a b c) d) (h' : Root (Q a b c) m)
    (hd : 0 < d) (hm : 0 < m) (co : d.Coprime m) : Root (Q a b c) (d*m) := by
  obtain ⟨x,_,hx⟩ := h
  obtain ⟨y,_,hy⟩ := h'
  obtain ⟨n,he,he'⟩ := chineseRemainder co x y
  have e : n+d*m ≡ x [MOD d] := (add_modEq_left_iff.mpr (dvd_mul_right ..)).trans he
  have e' : n+d*m ≡ y [MOD m] := (add_modEq_left_iff.mpr (dvd_mul_left ..)).trans he'
  exact ⟨n+d*m,by positivity,co.mul_dvd_of_dvd_of_dvd
    (((Q_mod e).dvd_iff (dvd_refl _)).mpr hx) (((Q_mod e').dvd_iff (dvd_refl _)).mpr hy)⟩

lemma roots_prod (s : Finset ℕ) (v : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Root (Q a b c) (p^v p)) :
    Root (Q a b c) (∏ p ∈ s, p^v p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert p s h ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' := fun q (hq : q ∈ s) => hs q (mem_insert_of_mem hq)
    rw [prod_insert h]
    apply hp.2.mul (ih hs') (pow_pos hp.1.pos _)
      (prod_pos fun q hq => pow_pos (hs' q hq).1.pos _)
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact coprime_pow_primes _ _ hp.1 (hs' q hq).1 (fun e => h (e.symm ▸ hq))

lemma base_properties (hr : First (Q a b c) r) (hi : IsPractical (initial (Q a b c) r))
    (B : ℕ) :
    ∃ M : ℕ, B < M ∧ IsPractical M ∧ Root (Q a b c) M ∧
      ∀ p : ℕ, p.Prime → p ∣ M → p ≤ r := by
  let f := Q a b c
  let I := initial f r
  have hi' : IsPractical I := hi
  have hrI : r ≤ I := le_of_dvd hi.1 (dvd_mul_left ..)
  have step (k : ℕ) : IsPractical (I*r^k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact ih.mul hr.1.pos (le_trans (hrI.trans (Nat.le_mul_of_pos_right _ (pow_pos hr.1.pos k)))
        ((sigma_ge ih.1).trans (Nat.le_succ _)))
  let k := B
  have hk : B < r^k := (Nat.lt_two_pow_self : B < 2^B).trans_le (Nat.pow_le_pow_left hr.1.two_le _)
  refine ⟨I*r^k,hk.trans_le (Nat.le_mul_of_pos_left _ hi'.1),step k,?_,?_⟩
  · let s := smaller r
    have hs : ∀ p ∈ s, p.Prime ∧ Root f (p ^ mq f p) :=
      fun _ hp => ⟨(mem_smaller.mp hp).2,hr.attained hp⟩
    unfold I initial
    rw [mul_assoc, ← _root_.pow_succ']
    apply (roots_prod s (mq f) hs).mul (hr.2.1 (k+1))
      (prod_pos fun _ hp => pow_pos (hs _ hp).1.pos _) (pow_pos hr.1.pos _)
    apply Coprime.symm
    apply Nat.coprime_prod_right_iff.mpr
    exact fun p hp => coprime_pow_primes _ _ hr.1 (hs p hp).1 (mem_smaller.mp hp).1.ne'
  · intro p hp hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact initial_factors hr.1 hp h
    · exact le_of_dvd hr.1.pos (hp.dvd_of_dvd_pow h)

/-- Append the auxiliary primes, recording the exact divisor sum and
the simultaneous root given by CRT. -/
lemma append_primes (hm : 0 < m) (hroot : Root (Q a b c) m)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ ¬p ∣ m ∧ Root (Q a b c) p) :
    Root (Q a b c) (m * ∏ p ∈ s, p) ∧
    sigma (m * ∏ p ∈ s, p) = sigma m * ∏ p ∈ s, (p+1) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert p s h ih =>
    obtain ⟨hp,hd,hr⟩ := hs p (mem_insert_self ..)
    have hs' := fun q (hq : q ∈ s) => hs q (mem_insert_of_mem hq)
    obtain ⟨h1,h2⟩ := ih hs'
    have hpos : 0 < m * ∏ q ∈ s, q := Nat.mul_pos hm (prod_pos fun q hq => (hs' q hq).1.pos)
    have co : p.Coprime (m * ∏ q ∈ s, q) :=
      (hp.coprime_iff_not_dvd.mpr hd).mul_right (Nat.coprime_prod_right_iff.mpr
        fun q hq => (coprime_primes hp (hs' q hq).1).mpr (fun e => h (e.symm ▸ hq)))
    rw [prod_insert h, prod_insert h, mul_comm p, ← mul_assoc]
    refine ⟨h1.mul hr hpos hp.pos co.symm,?_⟩
    rw [sigma_prime_mul hpos hp (hp.coprime_iff_not_dvd.mp co),h2]
    ring

end Practical
