import Sumsets.LemmaOne
import SumsetsII.Normalize

/-! Count arbitrary residue patterns, including patterns with gaps. -/
noncomputable section
open Filter Topology Finset Sumsets
open scoped Classical Pointwise
namespace SumsetsII

def width (R : Set ℕ) (q : ℕ) := ((range q).filter (· ∈ R)).card

/-- The union of the model blocks on page 4, with right endpoints extended by h. -/
def model (α γ : ℝ) (q h : ℕ) (R : Set ℕ) : Set ℕ :=
  {x | (∃ i ≥ 1, left α i ≤ x ∧ x < right α γ i + h) ∧ x % q ∈ R}

variable {α γ : ℝ} {q h : ℕ} {R S : Set ℕ}

theorem periodic_error (R : Set ℕ) (hq : 0 < q) (n : ℕ) :
    |C {x | x % q ∈ R} n - (width R q : ℝ)/q*n| ≤ q := by
  let T := {x | x % q ∈ R}
  have base : C T q = (width R q : ℝ) := by
    rw [card_C,width]
    congr 2
    apply filter_congr
    intro x hx
    simp only [T, Set.mem_ofPred_eq, Nat.mod_eq_of_lt (mem_range.mp hx)]
  have add (m : ℕ) : C T (q+m) = width R q + C T m := by
    unfold C at *
    rw [sum_range_add,base]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [T,add_comm q i]
  have full (t r : ℕ) : C T (q*t+r) = (width R q:ℝ)*t + C T r := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, add_comm (q*t),add_assoc,add,ih,Nat.cast_succ]; ring
  let r := n%q
  let t := n/q
  have eq : n = q*t+r := by rw [add_comm]; exact (Nat.mod_add_div _ _).symm
  have hr : (r:ℝ) < q := Nat.cast_lt.mpr (Nat.mod_lt n hq)
  have hd : (width R q:ℝ)/q ≤ 1 :=
    (div_le_one (by positivity)).mpr (base ▸ (bounds T q).2)
  change |C T n - _| ≤ _
  rw [eq, full, Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc,
    div_mul_cancel₀ _ (by positivity),abs_le]
  constructor <;> linarith [(bounds T r).1, (bounds T r).2,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) r),
    show (0:ℝ) ≤ width R q/(q:ℝ)*r by positivity]

theorem model_gap (ha : 1 < α) (hg : 0 < γ) {x i : ℕ}
    (hl : right α γ i + h ≤ x) (hr : x < left α (i+1)) : x ∉ model α γ q h R := by
  rintro ⟨⟨j,_,l,r⟩,_⟩
  rcases le_or_gt j i with hj|hj
  · have le : right α γ j ≤ right α γ i := Nat.succ_le_succ
      (Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le hj) hg.le))
    omega
  exact (not_le.mpr hr) ((Nat.ceil_mono (pow_le_pow_right₀ ha.le hj)).trans l)

/-- At most h extra points in a gap and a discrepancy ≤ 2q inside any block. -/
theorem model_pair (ha : γ < α) (hg : 1 < γ) (hq : 0 < q) (h : ℕ) (R : Set ℕ) :
    Pair (model α γ q h R) ((γ-1)*width R q/((α-1)*q))
      (α*(γ-1)*width R q/((α-1)*γ*q)) := by
  let T := model α γ q h R
  let P := {x | x % q ∈ R}
  apply formula hq hg ha (E:=2*(q:ℝ)+h)
  refine ⟨left_top (hg.trans ha),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with i hi
  obtain ⟨l,r⟩ := endpoints hg ha i
  refine ⟨l,r,?_,?_⟩
  · intro n hn hn'
    have e := segment (S:=T) (T:=P) hn (fun _ _ _ hx => hx.2)
    have f := segment (S:=P) (T:=T) hn
      (fun x hx hy hu => ⟨⟨i,hi,hx,by omega⟩,hu⟩)
    obtain ⟨a,b⟩ := abs_le.mp (periodic_error R hq n)
    obtain ⟨c,d⟩ := abs_le.mp (periodic_error R hq (left α i))
    unfold P T at *
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) h]
  · have aux := step T (Nat.le_add_right (right α γ i) h)
    rw [Nat.cast_add] at aux
    have le : C T (left α (i+1)) ≤ C T (right α γ i+h) := by
      rcases le_total (left α (i+1)) (right α γ i+h) with he|he
      · exact (step T he).1
      have e := segment (S:=T) (T:=∅) he (fun x hx hy hu =>
        (model_gap (hg.trans ha) (by linarith : 0 < γ) hx hy hu).elim)
      simpa [show ∀ n, C ∅ n = 0 by simp [C]] using e
    linarith [aux.2,Nat.cast_nonneg (α:=ℝ) q]

/-- A bounded number of exceptional points per geometric block gives zero
density. The geometric estimate sums the boundary errors through block i. -/
theorem exceptions_zero (ha : γ < α) (hg : 1 < γ)
    {M : ℕ} (cover : ∀ᶠ i in atTop, ∀ x, left α i + M ≤ x → x+M < right α γ i →
      x % q ∈ R → x ∈ S) :
    Tendsto (ratio (model α γ q h R \ S)) atTop (𝓝 0) := by
  let U := model α γ q h R \ S
  have p : Pair U 0 0 := by
    have f : Flow U (left α) (right α γ) ((↑(0:ℕ):ℝ)/↑(1:ℕ))
        (2*↑(M+h)+2*(↑(1:ℕ):ℝ)) := by
      apply flow_of (M:=M+h) (by decide) (by decide) (left_top (hg.trans ha))
      filter_upwards [cover] with i hi
      obtain ⟨l,r⟩ := endpoints hg ha i
      refine ⟨l,r,fun x hx hy => ⟨?_,by omega⟩,?_⟩
      · exact fun hu => (hu.2 (hi x (by omega) (by omega) hu.1.2)).elim
      · exact fun x hx hy hu => model_gap (hg.trans ha) (by linarith : 0 < γ)
          (by omega : right α γ i + h ≤ x) (by omega : x < left α (i+1)) hu.1
    simpa using formula (by decide : 0 < 1) hg ha f
  obtain ⟨hl,hu⟩ := ratio_bounds U
  exact tendsto_of_liminf_eq_limsup p.1 p.2 hu hl

theorem remove_exceptions {T : Set ℕ} {a b : ℝ} (sub : S ⊆ T)
    (ht : Pair T a b) (he : Tendsto (ratio (T \ S)) atTop (𝓝 0)) : Pair S a b := by
  have eq : ratio S + ratio (T \ S) = ratio T := by
    ext n
    rw [Pi.add_apply,ratio,ratio,ratio,← add_div]
    congr 1
    unfold C
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp [hi,sub hi]
    · simp [hi]
  obtain ⟨hl,hu⟩ := ratio_bounds S
  have e := limits_add_zero hl hu he
  rw [eq] at e
  exact ⟨e.1.symm.trans ht.1,e.2.symm.trans ht.2⟩

end SumsetsII
