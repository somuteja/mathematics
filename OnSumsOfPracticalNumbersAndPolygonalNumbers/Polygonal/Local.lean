module

public import Polygonal.Basic
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.PrimesCongruentOne

@[expose] public section
namespace Practical
open Nat

variable {p k s n d : ℕ}

lemma positive_rep (hd : 0 < d) (a : ZMod d) : ∃ x : ℕ, 0 < x ∧ (x : ZMod d) = a := by
  have : NeZero d := ⟨hd.ne'⟩
  exact ⟨a.val+d,by omega,by simp⟩

/-- The base case of Lemma 8. The finite field two-square theorem uses
intersection of the two quadratic images. Swap the coordinates if needed. -/
lemma two_squares_unit (hp : p.Prime) (h4 : p ≡ 1 [MOD 4]) (n : ℕ) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2+y^2 ≡ n [MOD p] ∧ ¬p ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have H : ∃ a b : ZMod p, a^2+b^2 = n ∧ b ≠ 0 := by
    by_cases h : (n : ZMod p) = 0
    · obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr
        (by unfold ModEq at h4; omega)
      exact ⟨a,1,by rw [h, sq, ← ha]; simp,one_ne_zero⟩
    obtain ⟨a,b,e⟩ := ZMod.sq_add_sq p n
    by_cases hb : b = 0
    · refine ⟨b,a,by rwa [add_comm],fun ha => h ?_⟩
      simp [← e,ha,hb]
    exact ⟨a,b,e,hb⟩
  obtain ⟨a,b,e,hb⟩ := H
  obtain ⟨x,hx,ex⟩ := positive_rep hp.pos a
  obtain ⟨y,hy,ey⟩ := positive_rep hp.pos b
  refine ⟨x,y,hx,hy,?_,?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rwa [ex,ey]
  · rwa [← ZMod.natCast_eq_zero_iff,ey]

/-- Lemma 8. Solve 2yℓ = (n-x²-y²)/p^k modulo p, then add p^k ℓ to y. -/
theorem lemma_8 (hp : p.Prime) (h4 : p ≡ 1 [MOD 4]) (n k : ℕ) (_hn : 0 < n)
    (hk : 0 < k) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2+y^2 ≡ n [MOD p^k] ∧ ¬p ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  induction k, hk using Nat.le_induction with
  | base => simpa using two_squares_unit hp h4 n
  | succ k hk ih =>
    obtain ⟨x,y,hx,hy,e,hu⟩ := ih
    obtain ⟨z,hz⟩ := e.dvd
    push_cast at hz
    have h2 : ¬p ∣ 2 := by
      have := hp.two_le
      unfold ModEq at h4
      intro hd
      have := le_of_dvd (by decide : 0 < 2) hd
      omega
    have hd : (2 : ZMod p)*y ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp h2))
        (mt (ZMod.natCast_eq_zero_iff y p).mp hu)
    obtain ⟨l,_,hl⟩ := positive_rep hp.pos ((z : ZMod p)/(2*y))
    have H : (p : ℤ) ∣ z - 2*(y : ℤ)*l := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hl,mul_div_cancel₀ _ hd,sub_self]
    refine ⟨x,y+p^k*l,hx,by omega,modEq_iff_dvd.mpr ?_,?_⟩
    · push_cast
      rw [show (n : ℤ) - (x^2 + (y+(p : ℤ)^k*l)^2) =
          (p : ℤ)^k * (z-2*y*l-(p : ℤ)^k*l^2) by
            rw [mul_sub, mul_sub, ← hz]; ring, pow_succ]
      exact mul_dvd_mul (dvd_refl _) (dvd_sub H
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k ≠ 0)) _))
    · exact fun h => hu ((Nat.dvd_add_left
        (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : k ≠ 0)) l)).mp h)

def LocalSum (s n d : ℕ) :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ polygon s x + polygon s y ≡ n [MOD d]

/-- The completed square in Lemma 9. Choose a positive representative of the inverse linear image. -/
lemma square_to_polygon (hs : 3 < s) (hd : 0 < d) (h2 : Coprime 2 d)
    (ha : Coprime (s-2) d) (u : ℕ) :
    ∃ x : ℕ, 0 < x ∧ 8*(s-2)*polygon s x + (s-4)^2 ≡ u^2 [MOD d] := by
  let a := s-2
  let b := s-4
  obtain ⟨x,hx,he⟩ := positive_rep hd (((↑(2*a) : ZMod d)⁻¹) * (u + (b : ZMod d)))
  have eq : (↑(2*a) : ZMod d)*x = u + (b : ZMod d) := by
    rw [he, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ (h2.mul_left ha), one_mul]
  have H : 2*polygon s x + b*x = a*x^2 := twice_polygon hs x
  have E := congrArg (fun t : ℕ => (t : ZMod d)) H
  refine ⟨x,hx,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  change ((8*a*polygon s x+b^2 : ℕ) : ZMod d) = ↑(u^2)
  push_cast at E eq ⊢
  calc
    _ = ((2 : ZMod d)*a*x-b)^2 := by
      have h := congrArg ((4*(a : ZMod d)) * ·) E
      calc
        _ = 4*(a : ZMod d)*(2*polygon s x+b*x) + b^2 - 4*a*b*x := by ring
        _ = _ := by rw [h]; ring
    _ = _ := by rw [eq,add_sub_cancel_right]

lemma local_of_squares (hs : 3 < s) (hd : 0 < d) (h2 : Coprime 2 d)
    (ha : Coprime (s-2) d) {u v : ℕ}
    (he : u^2+v^2 ≡ 8*(s-2)*n+2*(s-4)^2 [MOD d]) : LocalSum s n d := by
  obtain ⟨x,hx,ex⟩ := square_to_polygon hs hd h2 ha u
  obtain ⟨y,hy,ey⟩ := square_to_polygon hs hd h2 ha v
  have hc : Coprime (8*(s-2)) d := (h2.pow_left 3).mul_left ha
  refine ⟨x,y,hx,hy,ModEq.cancel_left_of_coprime hc.symm ?_⟩
  apply ModEq.add_right_cancel' (2*(s-4)^2)
  convert (ex.add ey).trans he using 1
  ring

theorem lemma_6 (hp : p.Prime) (ho : Odd p) (n : ℕ) (hn : 0 < n) (hs : 3 < s) :
    LocalSum s n p := by
  by_cases h : p ∣ s-2
  · have E (x : ℕ) : polygon s x ≡ x [MOD p] := by
      rw [polygon, add_modEq_right_iff]
      exact dvd_mul_of_dvd_left h _
    exact ⟨n,p,hn,hp.pos,((E n).add (E p)).trans (add_modEq_left_iff.mpr (dvd_refl p))⟩
  · let : Fact p.Prime := ⟨hp⟩
    -- Apply the quadratic image intersection argument to 2P and 2P - 2n.
    let a : ZMod p := ↑(s-2 : ℕ)
    let b : ZMod p := ↑(s-4 : ℕ)
    have ha : a ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp h
    obtain ⟨u,v,e⟩ := FiniteField.exists_root_sum_quadratic
      (Polynomial.degree_quadratic (b := -b) (c := 0) ha)
      (Polynomial.degree_quadratic (b := -b) (c := -(2*n)) ha)
      (by rw [ZMod.card, ← Nat.odd_iff]; exact ho)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at e
    obtain ⟨x,hx,ex⟩ := positive_rep hp.pos u
    obtain ⟨y,hy,ey⟩ := positive_rep hp.pos v
    have E (t : ℕ) : (2 : ZMod p)*polygon s t + b*t = a*(t : ZMod p)^2 := by
      have ht := congrArg (fun z : ℕ => (z : ZMod p)) (twice_polygon hs t)
      push_cast at ht
      exact ht
    refine ⟨x,y,hx,hy,ModEq.cancel_left_of_coprime (coprime_two_left.mpr ho).symm ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [← ex, ← ey] at e
    linear_combination E x + E y + e

/-- The prime required in Lemma 9. -/
def Suitable (s p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ¬p ∣ s-2 ∧ ∀ k n : ℕ, 0 < k → 0 < n → LocalSum s n (p^k)

theorem lemma_9 (hs : 3 < s) : ∃ p, Suitable s p := by
  obtain ⟨p,hp,hl,h4⟩ := exists_prime_gt_modEq_one s (by decide : 4 ≠ 0)
  have ho : Odd p := by rw [Nat.odd_iff]; unfold ModEq at h4; omega
  have ha : ¬p ∣ s-2 := by
    intro hd
    have := le_of_dvd (by omega : 0 < s-2) hd
    omega
  refine ⟨p,hp,ho,ha,fun k n hk hn => ?_⟩
  have : 0 < s-2 := by omega
  obtain ⟨u,v,_,_,he,_⟩ := lemma_8 hp h4 (8*(s-2)*n+2*(s-4)^2) k (by positivity) hk
  exact local_of_squares hs (pow_pos hp.pos _) ((coprime_two_left.mpr ho).pow_right k)
    ((hp.coprime_iff_not_dvd.mpr ha).symm.pow_right k) he

end Practical
