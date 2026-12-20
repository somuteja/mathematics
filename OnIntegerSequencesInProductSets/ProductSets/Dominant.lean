module

public import ProductSets.Lucas
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
open Finset Real
open scoped Classical goldenRatio

/-! # A direct proof for complex product sets and a dominant real root

Reduce the logarithms of the absolute values modulo the logarithm of
the dominant root. Each sufficiently late term then determines a distance
on a circle which exceeds the sum of all later distances.
-/
namespace ProductSets

private theorem gap {ι : Type*} (u v : ι → ℝ) (T : Finset ι) (a b : ℝ)
    (h : ∑ i ∈ T, |u i - v i| < b - a) :
    ∃ t : ℝ, a ≤ t ∧ t < b ∧ ∀ i ∈ T, (u i ≤ t ↔ v i ≤ t) := by
  induction T using Finset.strongInductionOn generalizing a with
  | _ T ih =>
    have ab : a < b := by
      have := sum_nonneg (s := T) (fun i _ => abs_nonneg (u i - v i))
      linarith
    by_cases ok : ∀ i ∈ T, (u i ≤ a ↔ v i ≤ a)
    · exact ⟨a,le_rfl,ab,ok⟩
    push Not at ok
    obtain ⟨i,hi,hbad⟩ := ok
    rw [← sum_erase_add _ _ hi] at h
    have aux : a ≤ max (u i) (v i) ∧ max (u i) (v i) ≤ a + |u i - v i| := by
      have h1 := le_abs_self (u i - v i)
      have h2 := neg_le_abs (u i - v i)
      grind
    obtain ⟨t,ht,hb,e⟩ := ih (T.erase i) (erase_ssubset hi) (max (u i) (v i)) (by linarith)
    refine ⟨t,aux.1.trans ht,hb,fun j hj => ?_⟩
    by_cases hij : j = i
    · subst j
      exact iff_of_true (max_le_iff.mp ht).1 (max_le_iff.mp ht).2
    exact e j (mem_erase.mpr ⟨hij,hj⟩)

private theorem tail (T : Finset ℕ) (m : ℕ) (h : ∀ n ∈ T, m ≤ n)
    {q : ℝ} (hp : 0 < q) (hq : q ≤ 2/5) :
    ∑ i ∈ T, q^i ≤ (5/3) * q^m := by
  induction T using Finset.strongInductionOn generalizing m with
  | _ T ih =>
    by_cases ht : T.Nonempty
    · let j := T.min' ht
      have hj : j ∈ T := T.min'_mem ht
      have b := ih (T.erase j) (erase_ssubset hj) (j+1) (by
        intro i hi
        exact Nat.succ_le_of_lt (lt_of_le_of_ne (T.min'_le i (mem_erase.mp hi).2)
          (mem_erase.mp hi).1.symm))
      rw [← sum_erase_add _ _ hj]
      rw [pow_succ] at b
      nlinarith only [b,pow_le_pow_of_le_one hp.le (by linarith : q ≤ 1) (h _ hj),
        mul_le_mul_of_nonneg_left hq (pow_nonneg hp.le j)]
    · rw [not_nonempty_iff_eq_empty.mp ht,sum_empty]
      positivity

private theorem metric_bound {V X : Type*} [PseudoMetricSpace X] (L R : ℕ → V)
    (f : V → X) (E : Finset ℕ) (S : Finset V) (ends : ∀ i ∈ E, L i ∈ S ∧ R i ∈ S)
    {q : ℝ} (hp : 0 < q) (hq : q ≤ 2/5)
    (d : ∀ i ∈ E, 9/10 * q^i ≤ dist (f (L i)) (f (R i)) ∧
      dist (f (L i)) (f (R i)) ≤ 11/10 * q^i) :
    E.card ≤ S.card - 1 := by
  rw [← one_mul (S.card - 1)]
  apply cut_bound L R E S 1 ends
  intro T sub ht
  let j := T.min' ht
  have hj : j ∈ T := T.min'_mem ht
  let u (i) := dist (f (L i)) (f (L j))
  let v (i) := dist (f (R i)) (f (L j))
  have e : ∑ i ∈ T.erase j, |u i - v i| < v j - 0 := by
    have b := tail (T.erase j) (j+1) (by
      intro i hi
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (T.min'_le i (mem_erase.mp hi).2)
        (mem_erase.mp hi).1.symm)) hp hq
    have c := sum_le_sum (s := T.erase j) fun i hi =>
      (abs_dist_sub_le (f (L i)) (f (R i)) (f (L j))).trans (d i (sub (mem_erase.mp hi).2)).2
    rw [← mul_sum] at c
    rw [pow_succ] at b
    unfold u v
    rw [dist_comm (f (R j))]
    nlinarith only [b,c,(d j (sub hj)).1,pow_pos hp j,
      mul_le_mul_of_nonneg_left hq (pow_nonneg hp.le j)]
  obtain ⟨t,ht',ht'',ok⟩ := gap u v _ _ _ e
  refine ⟨fun y => dist (f y) (f (L j)) ≤ t,
    ⟨j,hj,by simpa using ht',not_le.mpr ht''⟩,?_⟩
  apply le_trans (card_le_card (t := {j}) ?_) (card_singleton j).le
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact mem_singleton.mpr (by_contra fun ne => h (ok i (mem_erase.mpr ⟨ne,hi⟩)))

private theorem small_log {x : ℝ} (h : |x| ≤ 1/16) :
    9/10 * |x| ≤ |log (1-x)| ∧ |log (1-x)| ≤ 11/10 * |x| := by
  have hx := abs_le.mp h
  have xp : 0 < 1-x := by linarith
  have a := log_le_sub_one_of_pos xp
  have b := one_sub_inv_le_log_of_pos xp
  have e : -x ≤ (1-x) * log (1-x) := by
    nlinarith only [mul_le_mul_of_nonneg_left b xp.le, mul_inv_cancel₀ xp.ne']
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonpos (by linarith : log (1-x) ≤ 0)]
    constructor
    · linarith
    nlinarith [mul_le_mul_of_nonpos_right hx.2 (by linarith : log (1-x) ≤ 0)]
  · have l := log_nonneg (by linarith : 1 ≤ 1-x)
    rw [abs_of_nonpos h,abs_of_nonneg l]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hx.1 l]
    linarith

private theorem edge_length {α D q : ℝ} (ha : 3/2 ≤ α) (hd : 0 < D)
    (hq : |q| ≤ 2/5) {n : ℕ} (hn : 3 < n) {u : ℤ}
    (h : (u : ℝ) * D = α^n * (1-q^n)) {x y : ℂ} (he : x*y = u) :
    dist (↑(log ‖x‖ + log D) : AddCircle (log α)) (↑(-log ‖y‖)) = |log (1-q^n)| ∧
    |q^n| ≤ 1/16 := by
  have sq : |q^n| ≤ 1/16 := by
    rw [abs_pow]
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) hq n)
    apply le_trans (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2/5) (by norm_num)
      (show 4 ≤ n from hn))
    norm_num
  have ap : 0 < α := by linarith
  have al : 1/3 ≤ log α := by
    have e := log_le_log (by norm_num : (0 : ℝ) < 3/2) ha
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3/2)
    linarith
  have pos : 0 < 1-q^n := by linarith [le_abs_self (q^n)]
  have up : 0 < (u : ℝ) := pos_of_mul_pos_left (h.symm ▸ mul_pos (pow_pos ap n) pos) hd.le
  have eq : ‖x‖ * ‖y‖ = (u : ℝ) := by rw [← norm_mul, he, Complex.norm_intCast,abs_of_pos up]
  have xy := mul_ne_zero_iff.mp (eq.trans_ne up.ne')
  have logs : log ‖x‖ + log D - -log ‖y‖ = n • log α + log (1-q^n) := by
    have l := congrArg log h
    rw [log_mul up.ne' hd.ne',log_mul (pow_ne_zero _ ap.ne') pos.ne',log_pow,
      ← eq,log_mul xy.1 xy.2] at l
    rw [nsmul_eq_mul]
    linarith
  refine ⟨?_,sq⟩
  rw [dist_eq_norm, ← AddCircle.coe_sub, logs, AddCircle.coe_add, AddCircle.coe_nsmul,
    AddCircle.coe_period, smul_zero,zero_add]
  apply (AddCircle.norm_coe_eq_abs_iff _ (by linarith)).mpr
  linarith [(small_log sq).2, le_abs_self (log α)]

/-- An independent version of the complex bound for sequences with a
sufficiently dominant real root. Here q is the ratio of the other root to α. -/
theorem dominant_bound {u : ℕ → ℤ} {α D q : ℝ} (ha : 3/2 ≤ α) (hd : 0 < D)
    (hp : 0 < |q|) (hq : |q| ≤ 2/5)
    (h : ∀ n : ℕ, (u n : ℝ) * D = α^n * (1-q^n)) (B : Finset ℂ) :
    (sequenceValues u B).card ≤ 2 * B.card - 1 + 3 := by
  apply count_with_prefix
  intro E hn mem
  unfold InProduct at mem
  choose! x hx y hy he using mem
  let S := (univ : Finset Bool) ×ˢ B
  let f (v : Bool × ℂ) : AddCircle (log α) :=
    if v.1 then ↑(-log ‖v.2‖) else ↑(log ‖v.2‖ + log D)
  rw [← show S.card = 2 * B.card by simp [S]]
  apply metric_bound (fun i => (false,x i)) (fun i => (true,y i)) f E S _ hp hq
  · intro i hi
    obtain ⟨e,sq⟩ := edge_length ha hd hq (hn i hi) (h i) (he i hi)
    simp only [f,Bool.false_eq_true,↓reduceIte,e]
    simpa only [abs_pow] using small_log sq
  · intro i hi
    simp [S,hx i hi,hy i hi]

/-- Complex Fibonacci bound, with no external primitive-divisor input. -/
theorem complex_fibonacci_bound (B : Finset ℂ) :
    (sequenceValues (fun i => (Nat.fib i : ℤ)) B).card ≤ 2 * B.card - 1 + 3 := by
  have a : 3/2 ≤ φ := by nlinarith [one_lt_goldenRatio,goldenRatio_sq]
  apply dominant_bound (α := φ) (D := √5) (q := ψ / φ) a (by positivity)
  · exact abs_pos.mpr (div_ne_zero goldenConj_ne_zero goldenRatio_ne_zero)
  · rw [abs_div,abs_of_neg goldenConj_neg,abs_of_pos goldenRatio_pos,div_le_iff₀ goldenRatio_pos]
    nlinarith [goldenRatio_add_goldenConj,goldenRatio_sq,one_lt_goldenRatio]
  · intro n
    rw [Int.cast_natCast,coe_fib_eq,div_mul_cancel₀ _ (by positivity),div_pow ψ φ,mul_sub,mul_one,
      mul_div_cancel₀ _ (pow_ne_zero _ goldenRatio_ne_zero)]

end ProductSets
