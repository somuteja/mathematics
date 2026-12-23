module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Practical
open Polynomial

/-- The one-step Hensel lemma quoted in Section 2. The next digit
is unique as an element of ℤ/pℤ. -/
theorem hensel_step {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (f : ℤ[X]) (a : ℤ) (ha : (p : ℤ)^j ∣ f.eval a)
    (hs : ¬ (p : ℤ) ∣ f.derivative.eval a) :
    ∃! t : ZMod p, (p : ℤ)^(j+1) ∣ f.eval (a + t.val * (p : ℤ)^j) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := ha
  let d : ZMod p := ↑(f.derivative.eval a : ℤ)
  have hd : d ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hs
  have h (t : ZMod p) :
      (p : ℤ)^(j+1) ∣ f.eval (a + t.val * (p : ℤ)^j) ↔ t = -u / d := by
    let D := (p : ℤ)^j
    have hD : D ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a (t.val * D)
    have e : f.eval (a + t.val * D) =
        D * (D * (c*t.val^2) + (t.val * f.derivative.eval a + u)) := by
      rw [← hc,hu]
      unfold D
      ring
    rw [e, pow_succ, mul_dvd_mul_iff_left hD, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz : (D : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
      (dvd_pow_self _ hj.ne')
    push_cast
    rw [hz,zero_mul,zero_add,ZMod.natCast_zmod_val,add_eq_zero_iff_eq_neg,eq_div_iff hd]
  exact ⟨_,(h _).mpr rfl,fun t ht => (h t).mp ht⟩

end Practical
