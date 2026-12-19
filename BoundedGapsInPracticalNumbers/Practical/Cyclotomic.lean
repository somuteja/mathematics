module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient

@[expose] public section

open Nat Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Practical
noncomputable section

variable {n : ℕ}

theorem cyclotomic_factor (hn : 0 < n) (R : Type*) [CommRing R] :
    (X : R[X]) ^ n - 1 = ∏ d ∈ n.divisors, cyclotomic d R :=
  (prod_cyclotomic_eq_X_pow_sub_one hn R).symm

lemma eval_factor (hn : 0 < n) (x : ℝ) :
    ∏ d ∈ n.divisors, eval x (cyclotomic d ℝ) = x^n - 1 := by
  rw [← eval_prod, ← cyclotomic_factor hn]
  simp

private lemma invert_product {f g : ℕ → ℝ} (hf : ∀ i > 0, 0 < f i) (hg : ∀ i > 0, 0 < g i)
    (he : ∀ i > 0, ∏ d ∈ i.divisors, f d = g i) (hn : 0 < n) :
    f n = ∏ d ∈ n.divisors, g d ^ μ (n/d) := by
  have h := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (fun i hi => (hf i hi).ne') (fun i hi => (hg i hi).ne')).mp he n hn
  rw [← h, Nat.prod_divisorsAntidiagonal' (fun a b => g b ^ μ a)]

theorem cyclotomic_inversion (hn : 0 < n) {x : ℝ} (hx : 1 < x) :
    eval x (cyclotomic n ℝ) = ∏ d ∈ n.divisors, (x^d - 1) ^ μ (n/d) :=
  invert_product (f := fun i => eval x (cyclotomic i ℝ)) (g := fun i => x^i-1)
    (fun _ _ => cyclotomic_pos' _ hx)
    (fun _ hi => sub_pos.mpr (one_lt_pow₀ hx hi.ne')) (fun _ hi => eval_factor hi x) hn

theorem phi_moebius (hn : 0 < n) :
    (totient n : ℤ) = ∑ d ∈ n.divisors, μ (n/d) * (d : ℤ) := by
  have he : ∀ i : ℕ, 0 < i → ∑ d ∈ i.divisors, (totient d : ℤ) = (i : ℤ) := by
    intro i _
    exact_mod_cast sum_totient i
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := fun i => (totient i : ℤ))
    (g := fun i => (i : ℤ))).mp he n hn
  simp only [Int.cast_id] at h
  rw [← h, Nat.sum_divisorsAntidiagonal' (fun a b => μ a * (b : ℤ))]

def correction (d : ℕ) : ℝ := 1 - ((3 : ℝ)^d)⁻¹

private lemma correction_pos {d : ℕ} (hd : 0 < d) : 0 < correction d :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hd.ne'))

private lemma correction_le (d : ℕ) : correction d ≤ 1 := by
  unfold correction
  exact sub_le_self _ (by positivity)

private lemma prod_lower (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    1 - ∑ d ∈ s, ((3 : ℝ)^d)⁻¹ ≤ ∏ d ∈ s, correction d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert d s hd ih =>
    rw [sum_insert hd,prod_insert hd]
    have hp := (correction_pos (hs d (mem_insert_self ..))).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih fun x hx => hs x (mem_insert_of_mem hx)) hp)
    have h0 : 0 ≤ ((3 : ℝ)^d)⁻¹ := by positivity
    have h1 : 0 ≤ ∑ i ∈ s, ((3 : ℝ)^i)⁻¹ := by positivity
    unfold correction
    linarith [mul_nonneg h0 h1]

private lemma geometric (n : ℕ) :
    ∑ d ∈ Icc 1 n, ((3 : ℝ)^d)⁻¹ = (1 - ((3 : ℝ)^n)⁻¹) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, pow_succ, mul_inv_rev]
    ring

private lemma prod_half (n : ℕ) : (1:ℝ)/2 < ∏ d ∈ n.divisors, correction d := by
  have hs : n.divisors ⊆ Icc 1 n := fun _ h =>
    mem_Icc.mpr ⟨pos_of_mem_divisors h, divisor_le h⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun d => ((3 : ℝ)^d)⁻¹) hs
    (by intros; positivity)
  rw [geometric] at hle
  refine lt_of_lt_of_le ?_ (prod_lower _ (fun _ hd => pos_of_mem_divisors hd))
  linarith [show 0 < ((3 : ℝ)^n)⁻¹ by positivity]

def ratio (n : ℕ) : ℝ := eval 3 (cyclotomic n ℝ) / 3 ^ totient n

lemma ratio_product (hn : 0 < n) :
    ratio n = ∏ d ∈ n.divisors, correction d ^ μ (n/d) := by
  apply invert_product (f := ratio) (g := correction) _ (fun _ h => correction_pos h) _ hn
  · intro i _
    exact div_pos (cyclotomic_pos' _ (by norm_num)) (by positivity)
  · intro i hi
    unfold ratio correction
    rw [prod_div_distrib,eval_factor hi,prod_pow_eq_pow_sum, sum_totient,sub_div,div_self
      (by positivity : (3:ℝ)^i ≠ 0), one_div]

theorem ratio_bounds (hn : 0 < n) : (1:ℝ)/2 < ratio n ∧ ratio n < 2 := by
  have hcorrection (d : ℕ) (hd : d ∈ n.divisors) :
      correction d ≤ correction d ^ μ (n/d) ∧ correction d ≤ (correction d ^ μ (n/d))⁻¹ := by
    have hl := correction_le d
    have hu := hl.trans ((one_le_inv₀ (correction_pos (pos_of_mem_divisors hd))).mpr hl)
    rcases moebius_eq_or (n/d) with e|e|e <;> simp [e, hl, hu]
  have hpos : 0 < ratio n := div_pos (cyclotomic_pos' _ (by norm_num)) (by positivity)
  have h0 : ∀ d ∈ n.divisors, 0 ≤ correction d :=
    fun _ hd => (correction_pos (pos_of_mem_divisors hd)).le
  constructor
  · rw [ratio_product hn]
    exact (prod_half n).trans_le (prod_le_prod₀ h0 (fun d hd => (hcorrection d hd).1))
  · have hinv : (1:ℝ)/2 < (ratio n)⁻¹ := by
      rw [ratio_product hn, ← prod_inv_distrib]
      exact (prod_half n).trans_le (prod_le_prod₀ h0 (fun d hd => (hcorrection d hd).2))
    simpa using (lt_inv_comm₀ (by norm_num : (0:ℝ) < 1/2) hpos).mp hinv

/-- Integer evaluation, viewed as a natural number using positivity. -/
def Q (n : ℕ) := (eval (3:ℤ) (cyclotomic n ℤ)).toNat

lemma Q_cast (n : ℕ) : (Q n : ℝ) = eval 3 (cyclotomic n ℝ) := by
  have he := cyclotomic.eval_apply (3:ℤ) n (Int.castRingHom ℝ)
  have hp := Int.toNat_of_nonneg (cyclotomic_pos' n (by norm_num : (1:ℤ) < 3)).le
  have h := congrArg (Int.castRingHom ℝ) hp
  unfold Q
  rw [← he] at h
  simpa only [Int.coe_castRingHom, Int.cast_natCast, Int.cast_ofNat] using h

lemma Q_prod (hn : 0 < n) : ∏ d ∈ n.divisors, Q d = 3^n - 1 := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_prod, Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (3:ℕ)))]
  simp only [Q_cast, eval_factor hn, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem cyclotomic_bound (hn : 0 < n) :
    3 ^ (totient n - 1) < Q n ∧ Q n < 3 ^ (totient n + 1) := by
  obtain ⟨hl,hu⟩ := ratio_bounds hn
  unfold ratio at hl hu
  rw [← Q_cast, lt_div_iff₀ (by positivity)] at hl
  rw [← Q_cast, div_lt_iff₀ (by positivity)] at hu
  have hpow : (3:ℝ)^totient n = 3^(totient n - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel (totient_pos.mpr hn)]
  constructor
  · have ht : (3:ℝ)^(totient n - 1) < (Q n : ℝ) := by
      rw [hpow] at hl
      linarith [show 0 < (3:ℝ)^(totient n - 1) by positivity]
    exact_mod_cast ht
  · have ht : (Q n : ℝ) < 3^(totient n + 1) := by
      rw [pow_succ]
      linarith [show 0 < (3:ℝ)^totient n by positivity]
    exact_mod_cast ht

end
end Practical
