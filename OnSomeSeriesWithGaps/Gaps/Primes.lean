module
public import Gaps.Corollaries
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.Real.Irrational

/-! Section 3. Euler products for the quadratic character of conductor 8 and its
square. We evaluate their ratio using the Fourier series of B₂. -/

@[expose] public section
noncomputable section
open Real Finset
namespace Gaps

def twist (e : ℕ) : ℕ →*₀ ℝ where
  toFun n := (ZMod.χ₈ n : ℝ)^e / (n : ℝ)^2
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by simp [map_mul, mul_pow, div_mul_div_comm]

lemma twist_apply (e n : ℕ) : twist e n = (ZMod.χ₈ n : ℝ)^e / (n : ℝ)^2 := rfl

lemma twist_norm (e : ℕ) : Summable (fun n => ‖twist e n‖) := by
  refine hasSum_zeta_two.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [twist_apply, norm_div, norm_pow, norm_pow, Real.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_one₀ (norm_nonneg _)
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> norm_num

private lemma odd_sum :
    HasSum (twist 2) (row 2 2 0) := by
  rw [← zero_add (row 2 2 0)]
  apply HasSum.even_add_odd
  · exact hasSum_zero.congr_fun fun n => by rw [twist_apply, ZMod.χ₈_nat_eq_if_mod_eight]; simp
  · refine (row_sum (k := 2) (by decide) (by decide : 2 ≤ 2) 0).congr_fun fun n => ?_
    rw [twist_apply, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> first | omega | norm_num [term]

lemma numerator : ∑' n, twist 2 n = π^2/8 := by
  rw [odd_sum.tsum_eq]
  have h := two (s := 2) (by decide)
  have he := last_row (k := 2) (by decide) 2
  norm_num [zeta_two] at h he
  linarith

private lemma cos8 (n : ℕ) :
    cos (2*π*n*(1/8)) - cos (2*π*n*(3/8)) = √2 * (ZMod.χ₈ n : ℝ) := by
  rw [show 2*π*n*(3/8) = n*π - 2*π*n*(1/8) by ring, cos_nat_mul_pi_sub]
  have he : 2*π*n*(1/8) = (n%8 : ℕ)*π/4 + (↑(n/8 : ℕ) : ℝ)*(2*π) := by
    have hn : (n : ℝ) = (↑(n%8) : ℝ) + 8 * (↑(n/8) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div n 8).symm
    linear_combination π/4 * hn
  have hp : (-1:ℝ)^n = (-1:ℝ)^(n%8) := by
    conv_lhs => rw [← Nat.mod_add_div n 8, pow_add, pow_mul]
    norm_num
  rw [he, cos_add_nat_mul_two_pi, hp, ZMod.χ₈_nat_eq_if_mod_eight,
    show n%2 = n%8%2 by omega]
  have h3 : cos (3*π/4) = -(√2/2) := by
    rw [show 3*π/4 = π-π/4 by ring, cos_pi_sub, cos_pi_div_four]
  have h5 : cos (5*π/4) = -(√2/2) := by
    rw [show 5*π/4 = π/4+π by ring, cos_add_pi, cos_pi_div_four]
  have h7 : cos (7*π/4) = √2/2 := by
    rw [show 7*π/4 = 2*π-π/4 by ring, cos_two_pi_sub, cos_pi_div_four]
  have h := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases n%8 <;> norm_num [cos_pi_div_four, h3, h5, h7] <;> ring

private lemma cosine {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasSum (fun n : ℕ => 1 / (n : ℝ)^2 * cos (2*π*n*x)) (π^2 * (x^2-x+1/6)) := by
  convert hasSum_one_div_nat_pow_mul_cos (by decide : 1 ≠ 0) hx using 1
  norm_num [Polynomial.bernoulli_def, sum_range_succ, Polynomial.map_monomial,
    Polynomial.eval_monomial, bernoulli_one, bernoulli_two, Nat.choose, Nat.factorial]
  ring

lemma denominator : √2 * (∑' n, twist 1 n) = π^2/8 := by
  rw [← tsum_mul_left]
  have h := (cosine (by norm_num : (1/8:ℝ) ∈ Set.Icc 0 1)).sub
    (cosine (by norm_num : (3/8:ℝ) ∈ Set.Icc 0 1))
  convert h.tsum_eq using 1
  · refine tsum_congr fun n => ?_
    rw [← mul_sub, cos8, twist_apply, pow_one]
    ring
  · ring

/-- The denominator as the four progressions in Section 3. -/
lemma signed_rows :
    ∑' n, twist 1 n = row 8 2 0 + row 8 2 6 - row 8 2 2 - row 8 2 4 := by
  have h : HasSum (twist 1) (0 + ((row 8 2 0 + -row 8 2 4) + (-row 8 2 2 + row 8 2 6))) := by
    apply HasSum.even_add_odd
    · exact hasSum_zero.congr_fun fun n => by rw [twist_apply, ZMod.χ₈_nat_eq_if_mod_eight]; simp
    have hr := row_sum (k := 8) (by decide) (by decide : 2 ≤ 2)
    apply HasSum.even_add_odd
    · apply HasSum.even_add_odd
      · refine (hr 0).congr_fun fun m => ?_
        rw [twist_apply, ZMod.χ₈_nat_eq_if_mod_eight]
        split_ifs <;> first | omega | (norm_num [term]; ring)
      · refine (hr 4).neg.congr_fun fun m => ?_
        rw [twist_apply, ZMod.χ₈_nat_eq_if_mod_eight]
        split_ifs <;> first | omega | (norm_num [term]; ring)
    · apply HasSum.even_add_odd
      · refine (hr 2).neg.congr_fun fun m => ?_
        rw [twist_apply, ZMod.χ₈_nat_eq_if_mod_eight]
        split_ifs <;> first | omega | (norm_num [term]; ring)
      · refine (hr 6).congr_fun fun m => ?_
        rw [twist_apply, ZMod.χ₈_nat_eq_if_mod_eight]
        split_ifs <;> first | omega | (norm_num [term]; ring)
  rw [h.tsum_eq]
  ring

lemma unsigned_rows :
    ∑' n, twist 2 n = row 8 2 0 + row 8 2 6 + row 8 2 2 + row 8 2 4 := by
  rw [odd_sum.tsum_eq, split (by decide : 0 < 2) (by decide),
    split (by decide : 0 < 2*2) (by decide) 0,
    split (by decide : 0 < 2*2) (by decide) (0+2)]
  norm_num
  ring

def selected : Set Nat.Primes := {p | p.val % 8 = 3 ∨ p.val % 8 = 5}
def factor (p : Nat.Primes) : ℝ := ((p.val : ℝ)^2+1) / ((p.val : ℝ)^2-1)

private lemma local_factor (p : Nat.Primes) :
    selected.mulIndicator factor p = (1 - twist 2 p.val)⁻¹ / (1 - twist 1 p.val)⁻¹ := by
  have h : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hp : 0 < (p.val : ℝ) := by linarith
  have hs : 1 < (p.val : ℝ)^2 := by nlinarith
  have hn : (p.val : ℝ)^2 - 1 ≠ 0 := by linarith
  rw [twist_apply, twist_apply, ZMod.χ₈_nat_eq_if_mod_eight]
  by_cases hsel : p ∈ selected
  · rw [Set.mulIndicator_of_mem hsel, factor]
    change p.val % 8 = 3 ∨ p.val % 8 = 5 at hsel
    rw [ite_eq_right (by omega : ¬p.val%2 = 0),
      ite_eq_right (by omega : ¬(p.val%8 = 1 ∨ p.val%8 = 7))]
    push_cast
    rw [inv_div_inv]
    field_simp
    ring
  · rw [Set.mulIndicator_of_notMem hsel]
    change ¬(p.val % 8 = 3 ∨ p.val % 8 = 5) at hsel
    split_ifs <;> first | omega | norm_num
    have ht : 1 - ((p.val : ℝ)^2)⁻¹ ≠ 0 := by
      exact sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hs).ne'
    simp [ht]

lemma denom_ne : (∑' n, twist 1 n) ≠ 0 := by
  intro h
  have he := denominator
  rw [h, mul_zero] at he
  exact (by positivity : 0 < π^2/8).ne he

theorem series_product :
    HasProd (factor ∘ (Subtype.val : selected → Nat.Primes))
      ((row 8 2 0 + row 8 2 6 + row 8 2 2 + row 8 2 4) /
       (row 8 2 0 + row 8 2 6 - row 8 2 2 - row 8 2 4)) := by
  rw [← unsigned_rows, ← signed_rows, hasProd_subtype_iff_mulIndicator]
  exact ((EulerProduct.eulerProduct_completely_multiplicative_hasProd (twist_norm 2)).div₀
    (EulerProduct.eulerProduct_completely_multiplicative_hasProd (twist_norm 1)) denom_ne).congr_fun
      local_factor

/-- Equation (1). -/
theorem equation_1 : HasProd (factor ∘ (Subtype.val : selected → Nat.Primes)) (√2) := by
  have h := series_product
  rw [← unsigned_rows, ← signed_rows, numerator, ← denominator, mul_div_cancel_right₀ _ denom_ne] at h
  exact h

theorem infinitely_many_selected : Infinite selected := by
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite selected
  let q (p : selected) : ℚ := ((p.val.val : ℚ)^2+1) / ((p.val.val : ℚ)^2-1)
  apply irrational_sqrt_two
  refine ⟨∏ p, q p, ?_⟩
  rw [equation_1.unique (hasProd_fintype _)]
  simp [q, factor]

theorem infinitude_of_primes : Infinite Nat.Primes := by
  let := infinitely_many_selected
  exact Infinite.of_injective (Subtype.val : selected → Nat.Primes) Subtype.val_injective

end Gaps
