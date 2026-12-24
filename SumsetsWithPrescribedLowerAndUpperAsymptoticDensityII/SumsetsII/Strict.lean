import SumsetsII.LemmaOne

/-! The strict case, with γ = q/(k*t+h+1) and t = p−1.
We choose t ≥ h in both branches so that the endpoint shifts suffice. -/

noncomputable section
open Sumsets
open scoped Classical Pointwise
namespace SumsetsII

variable {a b : ℝ} {k : ℕ}

theorem parameters (ha : 0 < a) (hab : a < b) (hb : b < 1) (h : ℕ) (hk : 2 ≤ k) :
    ∃ t q : ℕ, h ≤ k*t+1 ∧ k*t+h+1 ≤ q ∧ (q:ℝ)*b < ↑(k*t+h+1) ∧
    (2*k-1:ℝ)*↑(k*t+h+1) < q*(2*k*b-a) := by
  have hK : (2:ℝ) ≤ k := by exact_mod_cast hk
  by_cases high : 2*k*b-a > 2*k-1
  · let m := k*h+h+1
    have hm : 0 < (m:ℝ) := by unfold m; positivity
    refine ⟨h,m,by have := Nat.le_mul_of_pos_left h (by omega : 0 < k); omega,le_rfl,
      mul_lt_of_lt_one_right hm hb,?_⟩
    rw [mul_comm (2*k-1:ℝ)]
    exact mul_lt_mul_of_pos_left high hm
  have hb' := ha.trans hab
  have hd : 0 < 2*k*b-a := by nlinarith
  let c := (2*k-1:ℝ)/(2*k*b-a)
  have hc : 1 ≤ c := (one_le_div hd).mpr (by linarith)
  have he : 0 < 1-c*b := by
    rw [sub_pos,show c*b = (2*k-1)*b/(2*k*b-a) by unfold c; ring]
    exact (div_lt_one hd).mpr (by linarith)
  obtain ⟨n,ht⟩ := exists_nat_gt (b/(1-c*b))
  let t := n+h
  let m := k*t+h+1
  have ht' := Nat.le_mul_of_pos_left t (by omega : 0 < k)
  have hm : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m by unfold m t at *; omega)
  let q := ⌊c*m⌋₊+1
  have hq : c*m < (q:ℝ) := by unfold q; rw [Nat.cast_succ ⌊c*m⌋₊]; exact Nat.lt_floor_add_one (c*m)
  have hq' : (q:ℝ) ≤ c*m+1 := by
    unfold q; rw [Nat.cast_succ ⌊c*m⌋₊]
    linarith [Nat.floor_le (mul_nonneg (by linarith : 0 ≤ c) (Nat.cast_nonneg (α:=ℝ) m))]
  refine ⟨t,q,by unfold t at *; omega,Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg m) hc).trans hq.le),?_,?_⟩
  · change (q:ℝ)*b < m
    linarith [mul_le_mul_of_nonneg_right hq' hb'.le,(div_lt_iff₀ he).mp (ht.trans_le hm)]
  · unfold c at hq
    rw [div_mul_eq_mul_div] at hq
    exact (div_lt_iff₀ hd).mp hq

theorem interior (ha : 0 < a) (hab : a < b) (hb : b < 1) (h : ℕ) (hk : 2 ≤ k) :
    ∃ A : Set ℕ, ∀ B : Set ℕ, Normal B h → Pair (k • A + B) a b := by
  obtain ⟨t,q,hov,le,hq,ht⟩ := parameters ha hab hb h hk
  let m : ℝ := ↑(k*t+h+1)
  let β := (m-q*a)/(k*(m-q*b))
  let α := (m-q*a)*b/((m-q*b)*a)
  have hp : 0 < q := by omega
  have hk' : (0:ℝ) < k := by positivity
  have h1 : 0 < m-q*b := sub_pos.mpr hq
  have h2 : 0 < m-q*a := by linarith [mul_lt_mul_of_pos_left hab (show (0:ℝ)<q by positivity)]
  have hβ : 2 < β := (lt_div_iff₀ (by positivity : 0 < k*(m-q*b))).mpr (by unfold m; linarith)
  have hα : k*β < α := by
    unfold α β
    field_simp
    exact hab
  have hK : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h3 : 0 < α-1 := by nlinarith
  have h4 : 0 < β := by linarith
  have h5 : (k*β-1)*m = a*((α-1)*q) := by
    unfold α β; field_simp; ring
  have h6 : α*a = b*(k*β) := by unfold α β; field_simp
  refine ⟨blocks α β (t+1) q 1,fun B hn => ?_⟩
  have H := normalized_lemma_2_1 (p:=t+1) (q:=q) hk (by omega) le hov hβ hα hn
  convert H using 1
  · exact ((div_eq_iff (by positivity)).mpr h5).symm
  · symm
    apply (div_eq_iff (by positivity)).mpr
    change α*(k*β-1)*m = _
    rw [mul_assoc,h5,← mul_assoc,h6]; ring

end SumsetsII
