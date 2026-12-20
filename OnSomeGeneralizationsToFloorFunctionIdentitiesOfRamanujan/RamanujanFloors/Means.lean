module

public import RamanujanFloors.Roots
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Jensen

/-! Section 4.3. The mean estimates, with nonnegative real shifts. -/
@[expose] public section
namespace RamanujanFloors
open Finset Real

private theorem log_lower {x : ℝ} (hx : 0 ≤ x) : x - x^2/2 ≤ log (1+x) := by
  let f (t : ℝ) := log (1+t) - (t - t^2/2)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (t^2/(1+t)) t := by
    have d := hasDerivAt_id' t
    have h := ((d.const_add 1).log (by dsimp; positivity)).sub (d.sub ((d.pow 2).div_const 2))
    convert h using 1
    norm_num
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t^2/(1+t)) (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by have ht' : 0 ≤ t := interior_subset ht; positivity)
  have h := hm (Set.mem_Ici.mpr le_rfl) hx hx
  simpa [f, sub_nonneg] using h

variable {l k : ℕ} {n : ℝ} {x : Fin l → ℝ}

private theorem weights (hl : 0 < l) : ∑ _ : Fin l, (l : ℝ)⁻¹ = 1 := by
  simp [hl.ne']

/-- Inequality (8) before taking floors. -/
theorem mean_upper (hl : 0 < l) (hk : 0 < k) (hn : 0 ≤ n) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, root k (n+x i) ≤ l * root k (n + (∑ i, x i)/l) := by
  have hl' : (0 : ℝ) < l := by positivity
  have hc := Real.concaveOn_rpow (p := (k : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
  have h := hc.le_map_sum (p := fun i => n+x i) (w := fun _ => (l : ℝ)⁻¹)
    (fun _ _ => by positivity) (weights hl) (fun i _ => add_nonneg hn (hx i))
  simp only [smul_eq_mul, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [show (l : ℝ)⁻¹ * (l*n + ∑ i, x i) = n + (∑ i, x i)/l by field_simp] at h
  exact (inv_mul_le_iff₀ hl').mp h

/-- Inequality (9), by weighted AM-GM. -/
theorem mean_lower (hl : 0 < l) (hk : 0 < k) (hn : 0 ≤ n) (hx : ∀ i, 0 ≤ x i) :
    l * root (l*k) (∏ i, (n+x i)) ≤ ∑ i, root k (n+x i) := by
  have hp (i : Fin l) := root_nonneg k (add_nonneg hn (hx i))
  have h := geom_mean_le_arith_mean_weighted univ (fun _ => (l : ℝ)⁻¹)
    (fun i => root k (n+x i)) (fun _ _ => by positivity) (weights hl) (fun i _ => hp i)
  rw [← mul_sum, inv_mul_eq_div] at h
  rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < l)]
  refine le_trans ?_ h
  apply le_of_pow_le_pow_left₀ (Nat.mul_pos hl hk).ne'
    (prod_nonneg fun i _ => rpow_nonneg (hp i) _)
  rw [root_pow (Nat.mul_pos hl hk) (prod_nonneg fun i _ => add_nonneg hn (hx i)), ← prod_pow]
  refine le_of_eq (prod_congr rfl ?_)
  intro i _
  rw [pow_mul, rpow_inv_natCast_pow (hp i) hl.ne', root_pow hk (add_nonneg hn (hx i))]


/-- The logarithmic estimate for (10). The proof works for shifts larger than n too. -/
private theorem log_sum (hl : 0 < l) (hn : 0 < n) (hx : ∀ i, 0 ≤ x i)
    {δ : ℝ} (hδ : ∑ i, x i ^ 2 ≤ 2*n*l*δ)
    (hq : 0 < n + (∑ i, x i)/l - δ) :
    (l : ℝ) * log (n + (∑ i, x i)/l - δ) ≤ ∑ i, log (n+x i) := by
  have hl' : (0 : ℝ) < l := by positivity
  have lo (i : Fin l) : log n + (x i / n - (x i / n)^2/2) ≤ log (n + x i) := by
    have e := log_lower (div_nonneg (hx i) hn.le)
    rw [show 1 + x i/n = (n+x i)/n by field_simp,
      log_div (by linarith [hx i]) hn.ne'] at e
    linarith
  have hi := log_le_sub_one_of_pos (div_pos hq hn)
  rw [log_div hq.ne' hn.ne'] at hi
  refine le_trans ?_ (sum_le_sum fun i _ => lo i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_sub_distrib, div_pow, ← sum_div]
  have h := mul_le_mul_of_nonneg_left hi hl'.le
  field_simp at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right h hn.le]

/-- Inequality (10), separating the analytic threshold from the arithmetic hypotheses. -/
theorem product_lower (hl : 0 < l) (hk : 0 < k) (hn : 0 < n) (hx : ∀ i, 0 ≤ x i)
    (bound : (l : ℝ)^(k-1) * (∑ i, x i ^ 2) ≤ 2*n)
    (hq : 0 < n + (∑ i, x i)/l - 1/(l : ℝ)^k) :
    (l : ℝ) * root k (n + (∑ i, x i)/l - 1/(l : ℝ)^k) ≤
      l * root (l*k) (∏ i, (n+x i)) := by
  have hl' : (0 : ℝ) < l := by positivity
  have hδ : ∑ i, x i ^ 2 ≤ 2*n*l*(1/(l : ℝ)^k) := by
    conv => rhs; arg 2; rhs; rw [← Nat.sub_add_cancel hk, pow_succ]
    field_simp
    simpa only [mul_comm] using bound
  have hpos (i : Fin l) : 0 < n+x i := add_pos_of_pos_of_nonneg hn (hx i)
  have hp : 0 < ∏ i, (n+x i) := prod_pos fun i _ => hpos i
  apply mul_le_mul_of_nonneg_left _ hl'.le
  apply le_of_pow_le_pow_left₀ (Nat.mul_pos hl hk).ne' (root_nonneg _ hp.le)
  rw [mul_comm l k, pow_mul, root_pow hk hq.le, mul_comm k l, root_pow (Nat.mul_pos hl hk) hp.le]
  rw [← log_le_log_iff (pow_pos hq l) hp, log_pow, log_prod (fun i _ => (hpos i).ne')]
  exact log_sum hl hn hx hδ hq

end RamanujanFloors
