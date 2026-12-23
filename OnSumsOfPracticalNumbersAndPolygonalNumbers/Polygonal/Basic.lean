module

public import Polygonal.Triangular

@[expose] public section
namespace Practical
open Nat

/-- The index starts at zero. Division by two is exact. -/
def polygon (s x : ℕ) := (s-2) * (x*(x-1)/2) + x

def OneSum (s n : ℕ) : Prop :=
  ∃ q x : ℕ, IsPractical q ∧ n = q + polygon s x

def TwoSum (s n : ℕ) : Prop :=
  ∃ q x y : ℕ, IsPractical q ∧ n = q + polygon s x + polygon s y

variable {s x y d : ℕ}

@[simp] lemma polygon_zero (s : ℕ) : polygon s 0 = 0 := by simp [polygon]
@[simp] lemma polygon_one (s : ℕ) : polygon s 1 = 1 := by simp [polygon]

lemma polygon_three (x : ℕ) : polygon 3 x = triangular x := by
  cases x with
  | zero => decide
  | succ k =>
    have h : polygon 3 (k+1) = triangular k + (k+1) := by
      simp [polygon,triangular,mul_comm (k+1) k]
    rw [h]
    nlinarith [twice_triangular k, twice_triangular (k+1)]

lemma le_polygon (s x : ℕ) : x ≤ polygon s x := Nat.le_add_left ..

lemma polygon_mono (s : ℕ) : Monotone (polygon s) := by
  intro a b hab
  unfold polygon
  gcongr

lemma twice_polygon (hs : 3 < s) (x : ℕ) :
    2*polygon s x + (s-4)*x = (s-2)*x^2 := by
  cases x with
  | zero => simp
  | succ k =>
    have e : polygon s (k+1) = (s-2)*triangular k + (k+1) := by
      simp only [polygon, Nat.add_sub_cancel, triangular, mul_comm (k+1) k]
    rw [e, show s-2 = s-4+2 by omega]
    nlinarith only [congrArg ((s-4+2) * ·) (twice_triangular k)]

lemma polygon_mod_aux (hs : 3 < s) (h : x ≡ y [MOD d]) :
    2*polygon s x ≡ 2*polygon s y [MOD d] := by
  apply ModEq.add_right_cancel (h.mul_left (s-4))
  rw [twice_polygon hs, twice_polygon hs]
  exact (h.pow 2).mul_left _

lemma polygon_mod (hs : 3 < s) (h : x ≡ y [MOD 2*d]) :
    polygon s x ≡ polygon s y [MOD d] :=
  ModEq.mul_left_cancel' (by decide : 2 ≠ 0) (polygon_mod_aux hs h)

lemma polygon_mod_odd (hs : 3 < s) (hd : Odd d) (h : x ≡ y [MOD d]) :
    polygon s x ≡ polygon s y [MOD d] :=
  ModEq.cancel_left_of_coprime (coprime_two_left.mpr hd).symm (polygon_mod_aux hs h)

/-- Lemma 7. Choose (4,4) or (4,1) according to parity. -/
theorem lemma_7 (n : ℕ) (_hn : 0 < n) (hs : 3 < s) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ ∀ a b : ℕ, a ≡ x [MOD 4] → b ≡ y [MOD 4] →
      polygon s a + polygon s b ≡ n [MOD 2] := by
  by_cases h : 2 ∣ n
  · refine ⟨4,4,by decide,by decide,fun a b ha hb => ?_⟩
    have e : 4 ≡ 0 [MOD 2*2] := by decide
    apply ((polygon_mod hs (ha.trans e)).add (polygon_mod hs (hb.trans e))).trans
    simp only [polygon_zero, ModEq]
    omega
  · refine ⟨4,1,by decide,by decide,fun a b ha hb => ?_⟩
    have e : 4 ≡ 0 [MOD 2*2] := by decide
    apply ((polygon_mod hs (ha.trans e)).add (polygon_mod hs (d := 2) hb)).trans
    simp only [polygon_zero, polygon_one, ModEq]
    omega

end Practical
