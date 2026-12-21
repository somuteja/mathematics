module

public import SigmaPowers.Generators
public import SigmaPowers.Counting

/-!
# Bounding the sum of the absolute Fourier coefficients

Use the derivative of the exponential to choose costs for greedy generation.
A character is determined by its values on the resulting generating set.
-/

@[expose] public section
open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Omega Classical
noncomputable section
namespace SigmaPowers

variable {G ι : Type} [AddCommGroup G] [Fintype G]

private lemma tangent (x y : ℝ) : exp x + exp x * (y - x) ≤ exp y := by
  have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x)) (exp_pos x).le
  rw [← Real.exp_add, add_sub_cancel] at this
  linarith

private lemma compare {s : Finset ι} {f : ι → G} {m : ℝ} (hm : 0 < m)
    (hd : DenseSeq s f m) (w : AddChar G ℂ → ι → ℝ) (hw : ∀ χ i, w χ i ≤ 0) :
    ∃ B : Finset ι, B.card ≤ Ω (Nat.card G) ∧
      (∀ L : AddSubgroup G, (∀ i ∈ B, f i ∈ L) → L = ⊤) ∧
      ∑ χ, exp (∑ i ∈ s, w χ i) ≤ ∑ χ, exp (m * ∑ i ∈ B, w χ i) := by
  let F := fun χ => exp (∑ i ∈ s, w χ i)
  let c := fun i => ∑ χ, F χ * (-w χ i)
  obtain ⟨B,hB,hgen,hc⟩ := generators hm hd c fun i => sum_nonneg fun χ _ =>
    mul_nonneg (exp_pos _).le (neg_nonneg.mpr (hw χ i))
  refine ⟨B,hB,hgen,?_⟩
  have he (A : Finset ι) : ∑ i ∈ A, c i = -∑ χ, F χ * ∑ i ∈ A, w χ i := by
    unfold c
    rw [sum_comm]
    simp only [mul_neg, sum_neg_distrib, mul_sum]
  rw [he, he, mul_neg, neg_le_neg_iff] at hc
  have h := sum_le_sum (s := (univ : Finset (AddChar G ℂ))) fun χ _ =>
    tangent (∑ i ∈ s, w χ i) (m * ∑ i ∈ B, w χ i)
  simp only [mul_sub, sum_add_distrib, sum_sub_distrib, mul_left_comm _ m, ← mul_sum] at h
  unfold F at hc
  linarith

omit [Fintype G] in
private lemma separate {B : Finset ι} {f : ι → G}
    (hgen : ∀ L : AddSubgroup G, (∀ i ∈ B, f i ∈ L) → L = ⊤)
    {χ ψ : AddChar G ℂ} (h : ∀ i ∈ B, χ (f i) = ψ (f i)) : χ = ψ := by
  let L : AddSubgroup G := {
    carrier := {x | χ x = ψ x}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq, AddChar.map_add_eq_mul] at *
      rw [ha,hb]
    neg_mem' := by
      intro a ha
      simp only [Set.mem_ofPred_eq, AddChar.map_neg_eq_inv] at *
      rw [ha] }
  apply AddChar.ext
  intro x
  change x ∈ L
  rw [hgen L h]
  trivial

def penalty (L : ℕ) (z : ℂ) : ℝ := if z = 1 then 0 else -(1 / (5 * (L : ℝ)^2))

private lemma massBound {L D : ℕ} (hL : 0 < L) (hD : 0 < D)
    (R : Finset ℂ) (hr : R.card ≤ L) (m : ℝ)
    (hm : m = 5 * (L : ℝ)^2 * log (3 * L * D)) :
    (∑ z ∈ R, exp (m * penalty L z)) ≤ exp (1 / (3 * (D : ℝ))) := by
  have e : m * (-(1 / (5 * (L : ℝ)^2))) = -log (3 * L * D) := by
    rw [hm]; field_simp
  calc
    _ ≤ ∑ z ∈ R, ((if z = 1 then 1 else 0) + (3 * (L : ℝ) * D)⁻¹) := by
      apply sum_le_sum
      intro z _
      unfold penalty
      split
      · simp; positivity
      · rw [e, Real.exp_neg, Real.exp_log (by positivity), zero_add]
    _ ≤ 1 + (L : ℝ) * (3 * (L : ℝ) * D)⁻¹ := by
      rw [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
      exact add_le_add (by split <;> simp)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity))
    _ = 1 / (3 * (D : ℝ)) + 1 := by field_simp; ring
    _ ≤ _ := Real.add_one_le_exp _

theorem mass_lt {L D : ℕ} (hL : 0 < L) (hD : 0 < D) (hrank : Ω (Nat.card G) ≤ D)
    {s : Finset ι} {f : ι → G} (hf : ∀ i, L • f i = 0)
    (hd : DenseSeq s f (5 * (L : ℝ)^2 * log (3 * L * D))) :
    ∑ χ : AddChar G ℂ, exp (∑ i ∈ s, penalty L (χ (f i))) < 2 := by
  let m := 5 * (L : ℝ)^2 * log (3 * L * D)
  have hl : 1 < (3 : ℝ) * L * D := by exact_mod_cast (by nlinarith : 1 < 3*L*D)
  have hm : 0 < m := mul_pos (by positivity) (Real.log_pos hl)
  obtain ⟨B,hB,hgen,hc⟩ := compare hm hd (fun χ i => penalty L (χ (f i)))
    (by intros; unfold penalty; split <;> first | exact le_rfl | exact neg_nonpos.mpr (by positivity))
  let R := (Polynomial.nthRoots L (1 : ℂ)).toFinset
  have hR : R.card ≤ L := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  let e : AddChar G ℂ → B → ℂ := fun χ i => χ (f i)
  have hin : Function.Injective e := fun _ _ he => separate hgen
    (fun i hi => congrFun he ⟨i,hi⟩)
  refine hc.trans_lt ?_
  calc
    _ ≤ ∑ g ∈ Fintype.piFinset (fun _ : B => R), ∏ i : B, exp (m * penalty L (g i)) := by
      apply sum_le_sum_of_injOn e hin.injOn
      · intro g hg
        obtain ⟨χ,_,rfl⟩ := mem_image.mp hg
        exact Fintype.mem_piFinset.mpr fun i => Multiset.mem_toFinset.mpr
          ((Polynomial.mem_nthRoots hL).mpr (by
            unfold e; rw [← AddChar.map_nsmul_eq_pow, hf, AddChar.map_zero_eq_one]))
      · intro χ _
        unfold e
        rw [← Real.exp_sum, ← mul_sum, sum_coe_sort B (fun j => penalty L (χ (f j)))]
      · intros; positivity
    _ = ∏ _i : B, ∑ z ∈ R, exp (m * penalty L z) :=
      (prod_univ_sum (fun _ : B => R) (fun _ z => exp (m * penalty L z))).symm
    _ ≤ ∏ _i : B, exp (1 / (3 * (D : ℝ))) := prod_le_prod₀
      (fun _ _ => by positivity) (fun _ _ => massBound hL hD R hR m rfl)
    _ ≤ exp (1 / 3) := by
      rw [prod_const, ← Real.exp_natCast_mul, card_univ, Fintype.card_coe, Real.exp_le_exp]
      field_simp
      exact_mod_cast hB.trans hrank
    _ < 2 := by
      apply lt_of_le_of_lt (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
      norm_num

end SigmaPowers
