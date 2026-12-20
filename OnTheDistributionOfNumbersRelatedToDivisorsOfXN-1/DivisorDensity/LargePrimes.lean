module

public import DivisorDensity.Necessary

/-! The effect of adjoining a large prime on cyclotomic factors. -/
@[expose] public section
noncomputable section
open Polynomial Finset
namespace DivisorDensity

private theorem expand_one {r p d : ℕ} (hp : r < p) :
    jet r (expand ℤ p (normalized d)) = 1 := by
  rw [← map_one (jet r), jet_eq]
  intro i hi
  rw [coeff_expand (by omega)]
  by_cases h : i = 0
  · simp [h]
  · have hn : ¬p ∣ i := fun e => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) e; omega
    simp [hn, coeff_one, h]

theorem phi_prime {d p r : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hr : r < p)
    (hn : ¬ p ∣ d) : phi r (d*p) = (phi r d)⁻¹ := by
  have h : 1 < d*p := lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_left _ hd)
  have e : normalized (d*p) * normalized d = expand ℤ p (normalized d) := by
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
  have e : normalized (d*p) = expand ℤ p (normalized d) := by
    simp only [normalized, ite_eq_right (show d*p ≠ 0 by omega),
      ite_eq_right h'.ne', ite_eq_right hd.ne', ite_eq_right h.ne',
      cyclotomic_expand_eq_cyclotomic hp hn]
  rw [e, expand_one hr]
  rfl

/-- Lemma 3.4, also allowing any positive d coprime to both primes. -/
theorem phi_two {d p q r : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hrp : r < p) (hrq : r < q) (hne : p ≠ q) (hnp : ¬p ∣ d) (hnq : ¬q ∣ d) :
    phi r (d*p*q) = phi r d := by
  rw [phi_prime (Nat.mul_pos hd hp.pos) hq hrq (by
    simp [hq.dvd_mul, hnq, hp.dvd_iff_eq hq.ne_one, hne]),
    phi_prime hd hp hrp hnp, inv_inv]

private theorem phi_power {d p r : ℕ} (hd : 0 < d) (hp : Nat.Prime p) (hr : r < p)
    (hn : ¬p ∣ d) (e : ℕ) :
    phi r (d*p^e) = if e = 0 then phi r d else if e = 1 then (phi r d)⁻¹ else 1 := by
  rcases e with _ | _ | e
  · simp
  · simp [phi_prime hd hp hr hn]
  · rw [pow_succ p (e+1), ← mul_assoc, phi_repeated (Nat.mul_pos hd (pow_pos hp.pos _)) hp hr
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)]
    simp

variable {ι : Type*}

private theorem fresh {s : Finset ι} {p : ι → ℕ} {d : ℕ}
    (e : ι → ℕ) (i : ι) (hp : (p i).Prime) (hd : ¬p i ∣ d)
    (hs : ∀ j ∈ s, (p j).Prime ∧ p j ≠ p i) :
    ¬ p i ∣ d * ∏ j ∈ s, p j ^ e j := by
  rw [hp.dvd_mul, or_iff_right hd]
  intro h
  obtain ⟨j,hj,dv⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  exact (hs j hj).2 (((hs j hj).1.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow dv))

/-- Lemma 3.3. Replacing a family of large primes preserves all coefficients
through degree r after normalization. The exponents may even be zero. -/
theorem replace_primes {s : Finset ι} {p q : ι → ℕ} {d r : ℕ}
    (hd : 0 < d) (e : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime ∧ r < p i ∧ ¬p i ∣ d)
    (hq : ∀ i ∈ s, (q i).Prime ∧ r < q i ∧ ¬q i ∣ d)
    (ip : Set.InjOn p s) (iq : Set.InjOn q s) :
    phi r (d * ∏ i ∈ s, p i ^ e i) = phi r (d * ∏ i ∈ s, q i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have sub : (s : Set ι) ⊆ (↑(insert i s : Finset ι) : Set ι) := subset_insert i s
    have reduce (b : ι → ℕ) (hb : ∀ j ∈ insert i s, (b j).Prime ∧ r < b j ∧ ¬b j ∣ d)
        (ib : Set.InjOn b (↑(insert i s : Finset ι) : Set ι)) :
        phi r (d * ∏ j ∈ insert i s, b j ^ e j) =
          let u := phi r (d * ∏ j ∈ s, b j ^ e j)
          if e i = 0 then u else if e i = 1 then u⁻¹ else 1 := by
      obtain ⟨pr,gt,nd⟩ := hb i (mem_insert_self ..)
      rw [prod_insert hi, mul_comm (b i ^ _), ← mul_assoc]
      refine phi_power (Nat.mul_pos hd (prod_pos fun j hj =>
        pow_pos (hb j (sub hj)).1.pos _)) pr gt (fresh e i pr nd ?_) _
      intro j hj
      exact ⟨(hb j (sub hj)).1, fun he => hi (ib (sub hj) (mem_insert_self ..) he ▸ hj)⟩
    rw [reduce p hp ip, reduce q hq iq, ih (fun j hj => hp j (sub hj))
      (fun j hj => hq j (sub hj)) (ip.mono sub) (iq.mono sub)]

end DivisorDensity
