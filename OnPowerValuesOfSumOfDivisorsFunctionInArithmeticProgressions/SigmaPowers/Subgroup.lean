module

public import SigmaPowers.Mass

/-!
# The explicit subgroup threshold

This is the finite abelian case of Lemma 2. The additive group need only
come with a positive common multiple L of the element orders.
-/

@[expose] public section
open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Omega Classical
noncomputable section
namespace SigmaPowers

private lemma root_distance {L : ℕ} (hL : 0 < L) {z : ℂ}
    (hz : z ^ L = 1) (hn : ‖z‖ = 1) (hne : z ≠ 1) :
    2 / (L : ℝ) ≤ ‖z - 1‖ := by
  have hg : ∑ i ∈ range L, z ^ i = 0 :=
    (mul_eq_zero.mp ((geom_sum_mul z L).trans (sub_eq_zero.mpr hz))).resolve_right (sub_ne_zero.mpr hne)
  have hb (i : ℕ) : ‖z ^ i - 1‖ ≤ i * ‖z - 1‖ := by
    rw [← geom_sum_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sum_le _ _).trans (by simp [norm_pow, hn])
  have hsum : (L : ℝ) ≤ (∑ i ∈ range L, (i : ℝ)) * ‖z - 1‖ := by
    rw [sum_mul]
    have h := (norm_sum_le (range L) (fun i => z ^ i - 1)).trans
      (sum_le_sum (fun i _ => hb i))
    simpa [sum_sub_distrib,hg] using h
  have hs : (∑ i ∈ range L, (i : ℝ)) * 2 ≤ (L : ℝ) * L := by
    rw [← Nat.cast_sum]
    exact_mod_cast (sum_range_id_mul_two L).trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < L by positivity)
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg (z-1))]

private lemma contraction {L : ℕ} (hL : 0 < L) {z : ℂ}
    (hz : z ^ L = 1) (hn : ‖z‖ = 1) : ‖1 + z‖ ≤ 2 * exp (penalty L z) := by
  unfold penalty
  split
  · subst z; simp [one_add_one_eq_two]
  next hne =>
    have hd := root_distance hL hz hn hne
    have he : ‖1 + z‖ ^ 2 + ‖z - 1‖ ^ 2 = 2 + 2 * ‖z‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    rw [hn] at he
    have hs : 4 / (L : ℝ)^2 ≤ ‖z - 1‖ ^ 2 := by
      simpa [div_pow, show (2 : ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (by positivity) hd 2
    have ha : ‖1 + z‖ ≤ 2 * (-(1 / (5 * (L : ℝ)^2)) + 1) := by
      rw [show 1 / (5 * (L : ℝ)^2) = (4 / (L : ℝ)^2) / 20 by ring]
      nlinarith [sq_nonneg (‖1+z‖ - 2), norm_nonneg (z-1)]
    exact ha.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num))

variable {G ι : Type} [AddCommGroup G] [Fintype G]

private lemma covers {L D : ℕ} (hL : 0 < L) (hD : 0 < D) (hrank : Ω (Nat.card G) ≤ D)
    {s : Finset ι} {f : ι → G} (hf : ∀ i, L • f i = 0)
    (hd : DenseSeq s f (5 * (L : ℝ)^2 * log (3 * L * D))) (y : G) :
    ∃ u ⊆ s, ∑ i ∈ u, f i = y := by
  let F := fun χ : AddChar G ℂ => χ (-y) * ∏ i ∈ s, (1 + χ (f i))
  let W := fun χ : AddChar G ℂ => exp (∑ i ∈ s, penalty L (χ (f i)))
  have hw : ∑ χ ∈ univ.erase 0, W χ < 1 := by
    have h : ∑ χ, W χ < 2 := mass_lt hL hD hrank hf hd
    have he := sum_erase_add univ W (mem_univ 0)
    have : W 0 = 1 := by simp [W,penalty]
    linarith
  have hb (χ : AddChar G ℂ) : ‖F χ‖ ≤ (2 : ℝ)^s.card * W χ := by
    simp only [F,W,norm_mul,AddChar.norm_apply,one_mul,norm_prod,Real.exp_sum]
    rw [← prod_const, ← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    exact contraction hL (by rw [← AddChar.map_nsmul_eq_pow,hf,AddChar.map_zero_eq_one])
      (χ.norm_apply _)
  by_contra! hno
  have hsum : ∑ χ, F χ = 0 := by
    have aux (χ : AddChar G ℂ) (u : Finset ι) :
        ∏ i ∈ u, χ (f i) = χ (∑ i ∈ u, f i) := by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => rw [prod_insert ha, sum_insert ha, ih, AddChar.map_add_eq_mul]
    simp only [F, prod_one_add, mul_sum, aux, ← AddChar.map_add_eq_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro u hu
    apply AddChar.sum_apply_eq_zero_iff_ne_zero.mpr
    exact fun he => hno u (mem_powerset.mp hu) (neg_add_eq_zero.mp he).symm
  have he := sum_erase_add univ F (mem_univ 0)
  rw [hsum] at he
  have hsmall := (norm_sum_le _ F).trans (sum_le_sum
    (s := univ.erase 0) (fun χ _ => hb χ))
  rw [eq_neg_of_add_eq_zero_left he, norm_neg, ← mul_sum] at hsmall
  have h0 : ‖F 0‖ = (2 : ℝ)^s.card := by simp [F, one_add_one_eq_two]
  rw [h0] at hsmall
  exact (lt_irrefl _) (hsmall.trans_lt (mul_lt_of_lt_one_right (by positivity) hw))

/-- The paper's ceiling in the subgroup bound. D counts prime factors with multiplicity. -/
def threshold (L D : ℕ) : ℕ :=
  ⌈5 * (L : ℝ)^2 * D * log (3 * L * D)⌉₊

/-- Lemma 2 in additive notation for a finite abelian group. In this setting one
can use its exponent, or any positive multiple L. Indexing by a finset of positions
allows arbitrary repetitions of the group values. -/
theorem lemma2 {L : ℕ} (hL : 0 < L) (hG : 1 < Nat.card G) (hkill : ∀ x : G, L • x = 0)
    (s : Finset ι) (f : ι → G) (hne : ∀ i ∈ s, f i ≠ 0)
    (hs : threshold L (Ω (Nat.card G)) ≤ s.card) :
    ∃ H : AddSubgroup G, H ≠ ⊥ ∧ ∀ y ∈ H,
      ∃ u ⊆ s, (∀ i ∈ u, f i ∈ H) ∧ ∑ i ∈ u, f i = y := by
  let D := Ω (Nat.card G)
  let m := 5 * (L : ℝ)^2 * log (3 * L * D)
  have hb : m * Ω (Nat.card G) ≤ (s.card : ℝ) := by
    unfold m D
    rw [mul_right_comm _ (log _)]
    exact Nat.ceil_le.mp hs
  obtain ⟨H,u,g,hH,hu,hg,hd⟩ := dense_subgroup hG hne hb
  have hr : Ω (Nat.card H) ≤ D := by
    by_cases h : H = ⊤
    · simp [h,D]
    · simpa only [D,AddSubgroup.card_top] using (rank_lt (lt_top_iff_ne_top.mpr h)).le
  have hk (i) : L • g i = 0 := Subtype.ext (hkill (g i))
  refine ⟨H,hH,?_⟩
  intro y hy
  obtain ⟨v,hv,he⟩ := covers hL (cardFactors_pos_iff_one_lt.mpr hG) hr hk hd ⟨y,hy⟩
  refine ⟨v,hv.trans hu,fun i hi => (hg i (hv hi)) ▸ (g i).property,?_⟩
  have h := congrArg H.subtype he
  rw [map_sum] at h
  exact (sum_congr rfl fun i hi => (hg i (hv hi)).symm).trans h

end SigmaPowers
