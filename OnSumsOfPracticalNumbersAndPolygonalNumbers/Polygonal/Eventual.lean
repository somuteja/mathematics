module

public import Polygonal.CRT
public import Polygonal.Primorial

@[expose] public section
namespace Practical
open Nat

variable {s n p r : ℕ}

def bound (s p : ℕ) := (s-2)*(2*p)^2

/-- Real extension of the polynomial of Section 2, for s ≥ 4. -/
noncomputable def realPolygon (s : ℕ) (x : ℝ) :=
  (((s : ℝ)-2)*x^2 - ((s : ℝ)-4)*x)/2

lemma realPolygon_nat (hs : 3 < s) (x : ℕ) :
    realPolygon s x = (polygon s x : ℝ) := by
  have h : (2 : ℝ)*polygon s x + ↑(s-4 : ℕ)*x = ↑(s-2 : ℕ)*(x : ℝ)^2 := by
    exact_mod_cast twice_polygon hs x
  rw [Nat.cast_sub (by omega : 4 ≤ s), Nat.cast_sub (by omega : 2 ≤ s)] at h
  norm_num at h
  unfold realPolygon
  linarith

/-- An explicit constant works for every p, in particular the least suitable prime. -/
lemma quadratic_bound (hs : 3 < s) (p : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    2*realPolygon s (2*p*x) ≤ (bound s p : ℝ)*x^2 := by
  have hx' : 0 ≤ x := by linarith
  unfold realPolygon bound
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ s)]
  push_cast
  have h4 : 0 ≤ (s : ℝ)-4 := sub_nonneg.mpr (by exact_mod_cast hs)
  nlinarith only [mul_nonneg h4 (show (0 : ℝ) ≤ 2*p*x by positivity)]

theorem lemma_10 (hs : 3 < s) (p : ℕ) :
    ∃ A : ℝ, ∀ x : ℝ, 1 ≤ x → 2*realPolygon s (2*p*x)/x^2 ≤ A := by
  refine ⟨bound s p,fun x hx => (div_le_iff₀ ?_).mpr (quadratic_bound hs p x hx)⟩
  exact pow_pos (by linarith) _

lemma quadratic_bound_nat (hs : 3 < s) (p m : ℕ) (hm : 0 < m) :
    2*polygon s (2*p*m) ≤ bound s p*m^2 := by
  have h := quadratic_bound hs p m (by exact_mod_cast hm)
  rw [show (2 : ℝ)*p*m = ↑(2*p*m : ℕ) by push_cast; rfl, realPolygon_nat hs] at h
  exact_mod_cast h

/-- Stop just before the first exponent where 2 P_s(2m) reaches n. -/
lemma choose_scale (hp : p.Prime) (r : ℕ) (hn : 2*polygon s (2*primorial r) < n) :
    ∃ k : ℕ, 2*polygon s (2*(primorial r*p^k)) < n ∧
      n ≤ 2*polygon s (2*p*(primorial r*p^k)) := by
  have H : ∃ k : ℕ, n ≤ 2*polygon s (2*(primorial r*p^k)) := by
    refine ⟨n,?_⟩
    have h := (Nat.lt_pow_self (n := n) hp.one_lt).trans_le
      (Nat.le_mul_of_pos_left _ (primorial_pos r))
    have := le_polygon s (2*(primorial r*p^n))
    omega
  have h := Nat.find_spec H
  cases e : Nat.find H with
  | zero => simp [e] at h; omega
  | succ k =>
    refine ⟨k,lt_of_not_ge (Nat.find_min H (by omega : k < Nat.find H)),?_⟩
    rw [e, pow_succ, show 2*(primorial r*(p^k*p)) = 2*p*(primorial r*p^k) by ring] at h
    exact h

lemma represent_above (hs : 3 < s) (hp : Suitable s p) (hr : p ≤ r)
    (hA : bound s p * primorial r ≤ sigma (primorial r))
    (hn : 2*polygon s (2*primorial r) < n) :
    ∃ q x y : ℕ, IsPractical q ∧ 0 < x ∧ 0 < y ∧ n = q + polygon s x + polygon s y := by
  obtain ⟨k,hl,hu⟩ := choose_scale hp.1 r hn
  let m := primorial r*p^k
  have hpr : IsPractical m := practical_scale hp.1 hr k
  have hm := hpr.1
  obtain ⟨x,y,hxp,hx,hyp,hy,e⟩ := (local_primorial hs hp hr (by omega : 0 < n) k).short hs hm
  have hlt : polygon s x + polygon s y < n := by
    have := polygon_mono s hx
    have := polygon_mono s hy
    omega
  obtain ⟨t,ht⟩ := (modEq_iff_exists_eq_add hlt.le).mp e
  have htpos : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
    omega
  have hσ : bound s p*m ≤ sigma m :=
    sigma_scale hA (primorial_pos r) hm (dvd_mul_right ..)
  have hle : t ≤ sigma m := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      m*t ≤ n := by rw [ht]; exact Nat.le_add_left ..
      _ ≤ 2*polygon s (2*p*m) := hu
      _ ≤ bound s p*m^2 := quadratic_bound_nat hs p m hm
      _ = m*(bound s p*m) := by ring
      _ ≤ m*sigma m := Nat.mul_le_mul_left m hσ
  refine ⟨m*t,x,y,lemma_4 hpr htpos (by omega),hxp,hyp,?_⟩
  rw [ht]
  change polygon s x + polygon s y + m*t = _
  ring

/-- Theorem 2. Take the least suitable prime and the least cutoff for
the initial prime product, then N(s) = 2 P_s(2 primorial(r)). -/
theorem theorem_2_positive (s : ℕ) (hs : 3 < s) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n →
      ∃ q x y : ℕ, IsPractical q ∧ 0 < x ∧ 0 < y ∧ n = q + polygon s x + polygon s y := by
  classical
  let p := Nat.find (lemma_9 hs)
  have hp : Suitable s p := Nat.find_spec (lemma_9 hs)
  let H := large_primorial p (bound s p)
  let r := Nat.find H
  have hr : p ≤ r ∧ bound s p * primorial r ≤ sigma (primorial r) := Nat.find_spec H
  refine ⟨2*polygon s (2*primorial r),?_,fun _ => represent_above hs hp hr.1 hr.2⟩
  have := le_polygon s (2*primorial r)
  have := primorial_pos r
  omega

theorem theorem_2 (s : ℕ) (hs : 3 < s) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n → TwoSum s n := by
  obtain ⟨N,hN,H⟩ := theorem_2_positive s hs
  refine ⟨N,hN,fun n hn => ?_⟩
  obtain ⟨q,x,y,hq,_,_,he⟩ := H n hn
  exact ⟨q,x,y,hq,he⟩

end Practical
