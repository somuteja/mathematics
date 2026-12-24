import Sumsets.LemmaOne

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

variable {a b : ℝ} {k : ℕ}

theorem parameters (ha : 0 < a) (hab : a < b) (hb : b < 1) (hk : 2 ≤ k) :
    ∃ t q : ℕ, k*t+1 ≤ q ∧ (q:ℝ)*b < ↑(k*t+1) ∧
    (2*k-1:ℝ)*↑(k*t+1) < q*(2*k*b-a) := by
  have hK : (2:ℝ) ≤ k := by exact_mod_cast hk
  by_cases h : 2*k*b-a > 2*k-1
  · exact ⟨0,1,by simp,by simpa,by simpa⟩
  have hb' := ha.trans hab
  have hd : 0 < 2*k*b-a := by nlinarith
  let c := (2*k-1:ℝ)/(2*k*b-a)
  have hc : 1 ≤ c := (one_le_div hd).mpr (by linarith)
  have he : 0 < 1-c*b := by
    rw [sub_pos,show c*b = (2*k-1)*b/(2*k*b-a) by unfold c; ring]
    exact (div_lt_one hd).mpr (by linarith)
  obtain ⟨t,ht⟩ := exists_nat_gt (b/(1-c*b))
  let m := k*t+1
  have hm : (t:ℝ) ≤ m := by
    exact_mod_cast (Nat.le_mul_of_pos_left t (by omega : 0 < k)).trans (Nat.le_succ _)
  let q := ⌊c*m⌋₊+1
  have hq : c*m < (q:ℝ) := by unfold q; rw [Nat.cast_succ ⌊c*m⌋₊]; exact Nat.lt_floor_add_one (c*m)
  have hq' : (q:ℝ) ≤ c*m+1 := by
    unfold q; rw [Nat.cast_succ ⌊c*m⌋₊]
    linarith [Nat.floor_le (mul_nonneg (by linarith : 0 ≤ c) (Nat.cast_nonneg (α:=ℝ) m))]
  refine ⟨t,q,Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg m) hc).trans hq.le),?_,?_⟩
  · change (q:ℝ)*b < m
    linarith [mul_le_mul_of_nonneg_right hq' hb'.le,(div_lt_iff₀ he).mp (ht.trans_le hm)]
  · unfold c at hq
    rw [div_mul_eq_mul_div] at hq
    exact (div_lt_iff₀ hd).mp hq

theorem interior (ha : 0 < a) (hab : a < b) (hb : b < 1) (hk : 2 ≤ k) :
    ∃ A : Set ℕ, Pair (k • A) a b := by
  obtain ⟨t,q,le,hq,ht⟩ := parameters ha hab hb hk
  let m : ℝ := ↑(k*t+1)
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
  refine ⟨blocks α β (t+1) q 0,?_⟩
  have h := lemma_1 (p:=t+1) (q:=q) hk (by omega) le hβ hα
  convert h using 1
  · exact ((div_eq_iff (by positivity)).mpr h5).symm
  · symm
    apply (div_eq_iff (by positivity)).mpr
    change α*(k*β-1)*m = _
    rw [mul_assoc,h5,← mul_assoc,h6]; ring

end Sumsets
