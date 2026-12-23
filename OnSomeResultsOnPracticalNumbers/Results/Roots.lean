module

public import Results.Hensel
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Practical
open Nat

def Q (a b c n : ℕ) := a*n^2 + b*n + c

def Root (f : ℕ → ℕ) (d : ℕ) := ∃ n : ℕ, 0 < n ∧ d ∣ f n

/-- The assertion m_q(p) = ∞, expressed without a choice of extended naturals. -/
def AllPowers (f : ℕ → ℕ) (p : ℕ) := ∀ k : ℕ, Root f (p^k)

variable {a b c p r : ℕ}

lemma Q_mod {d x y : ℕ} (h : x ≡ y [MOD d]) :
    Q a b c x ≡ Q a b c y [MOD d] :=
  (((h.pow 2).mul_left a).add (h.mul_left b)).add_right c

lemma linear_root {d u v : ℕ} (hd : 0 < d) (hu : u.Coprime d) :
    ∃ x : ℕ, d ∣ u*x + v := by
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨((u : ZMod d)⁻¹ * (-v)).val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ hu]
  simp

/-- The Hensel step used in Lemmas 2.1 and 2.4. The linear congruence
determines the correction to the next digit. -/
lemma lift_simple (hp : p.Prime) (hr : 0 < r) (h : p ∣ Q a b c r)
    (hs : ¬ p ∣ 2*a*r+b) : AllPowers (Q a b c) p := by
  suffices ∀ i : ℕ, ∃ n : ℕ, 0 < n ∧ p^(i+1) ∣ Q a b c n ∧ n ≡ r [MOD p] by
    intro k
    obtain ⟨n,hn,hd,_⟩ := this k
    exact ⟨n,hn,(pow_dvd_pow p (Nat.le_succ k)).trans hd⟩
  intro i
  induction i with
  | zero => exact ⟨r,hr,by simpa,ModEq.refl _⟩
  | succ i ih =>
    obtain ⟨n,hn,hz,he⟩ := ih
    have hne : ¬ p ∣ 2*a*n+b :=
      mt (((he.mul_left (2*a)).add_right b).dvd_iff (dvd_refl p)).mp hs
    let f : Polynomial ℤ := Polynomial.C (a : ℤ)*Polynomial.X^2 +
      Polynomial.C (b : ℤ)*Polynomial.X + Polynomial.C (c : ℤ)
    have eval (x : ℕ) : f.eval (x : ℤ) = ↑(Q a b c x) := by simp [f,Q]
    have deriv : f.derivative.eval (n : ℤ) = ↑(2*a*n+b : ℕ) := by
      simp [f,Polynomial.derivative_pow]
      ring
    have hz' : (p : ℤ)^(i+1) ∣ f.eval (n : ℤ) := by rw [eval]; exact_mod_cast hz
    have hs' : ¬ (p : ℤ) ∣ f.derivative.eval (n : ℤ) := by rw [deriv]; exact_mod_cast hne
    obtain ⟨t,ht,_⟩ := hensel_step hp (Nat.succ_pos i) f n hz' hs'
    refine ⟨n+t.val*p^(i+1), by omega, ?_, ?_⟩
    · rw [← Int.natCast_dvd_natCast, ← eval]
      push_cast
      exact ht
    · exact (add_modEq_left_iff.mpr ((dvd_pow_self p (Nat.succ_ne_zero i)).trans
        (dvd_mul_left ..))).trans he

/-- Lemma 2.1. For a nonzero discriminant use Schur's elementary
construction with the discriminant as the list of primes to avoid. -/
theorem lemma_2_1 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ p : ℕ, p.Prime ∧ AllPowers (Q a b c) p := by
  by_cases he : b^2 = 4*a*c
  · obtain ⟨p,hp,hpr⟩ := exists_infinite_primes (4*a+1)
    have co : (4*a).Coprime p := (coprime_of_lt_prime (by positivity) hp hpr).symm
    refine ⟨p,hpr, fun k => ?_⟩
    have hd := pow_pos hpr.pos k
    obtain ⟨x,hx⟩ := linear_root (v := b) hd
      ((co.of_dvd_left (show 2*a ∣ 4*a from mul_dvd_mul (by decide) (dvd_refl _))).pow_right k)
    let n := x + p^k
    have hl : p^k ∣ 2*a*n + b := by
      rw [show 2*a*n+b = 2*a*x+b+p^k*(2*a) by unfold n; ring]
      exact dvd_add hx (dvd_mul_right ..)
    refine ⟨n, by unfold n; omega, (co.pow_right k).symm.dvd_of_dvd_mul_left ?_⟩
    rw [show 4*a*Q a b c n = (2*a*n+b)^2 by unfold Q; rw [mul_add (4*a), ← he]; ring]
    exact dvd_pow hl (by decide)
  let D := (b^2 : ℤ) - 4*a*c
  have hD : D ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  let d := D.natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr hD
  have hl : 0 < b*d := by positivity
  obtain ⟨p,hp,hdv⟩ := exists_prime_and_dvd (show a*c*d^2+b*d+1 ≠ 1 by omega)
  have hpd : ¬ p ∣ d := by
    intro h
    have h' : p ∣ a*c*d^2+b*d :=
      dvd_add ((dvd_pow h (by decide : 2 ≠ 0)).trans (dvd_mul_left ..)) (h.trans (dvd_mul_left ..))
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right h').mpr hdv)
  let r := c*d
  have hr : p ∣ Q a b c r := by
    rw [show Q a b c r = c*(a*c*d^2+b*d+1) by unfold Q r; ring]
    exact hdv.trans (dvd_mul_left ..)
  refine ⟨p,hp,lift_simple hp (by unfold r; positivity) hr ?_⟩
  intro h
  have e : D = ((↑(2*a*r+b : ℕ) : ℤ))^2 - 4*a*↑(Q a b c r) := by
    unfold D Q
    push_cast
    ring
  have h' : (p : ℤ) ∣ D := by
    rw [e]
    exact dvd_sub (dvd_pow (Int.natCast_dvd_natCast.mpr h) (by decide))
      ((Int.natCast_dvd_natCast.mpr hr).trans (dvd_mul_left ..))
  exact hpd (by simpa [d] using Int.natAbs_dvd_natAbs.mpr h')

/-- Lemma 2.4, starting at 1 and choosing the correction modulo 2. -/
theorem lemma_2_4 (hab : ¬ 2 ∣ a*b) (hc : 2 ∣ c) : AllPowers (Q a b c) 2 := by
  have ha : ¬ 2 ∣ a := fun h => hab (h.trans (dvd_mul_right ..))
  have hb : ¬ 2 ∣ b := fun h => hab (h.trans (dvd_mul_left ..))
  apply lift_simple prime_two (r := 1) (by decide)
  · simp only [Q, one_pow, mul_one]
    omega
  · omega

end Practical
