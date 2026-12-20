module
public import Coefficients.Height
public import Mathlib.NumberTheory.Chebyshev

/-! The maximal order of the divisor function. Split prime factors at
log n / (log log n)^3. Chebyshev's estimates suffice on primorials. -/
@[expose] public section
noncomputable section
open Real Finset Filter Chebyshev
namespace Coefficients

theorem log2pos : 0 < log 2 := log_pos (by norm_num)

theorem logNat : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem logLogNat : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
  tendsto_log_atTop.comp logNat

theorem logRatio : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private theorem log_factorization {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p = log n := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne',Nat.cast_prod]
  rw [Real.log_prod (by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity)]
  simp [Real.log_pow]

private theorem log_D {n : ℕ} (hn : 0 < n) :
    log (D n) = ∑ p ∈ n.primeFactors, log ((n.factorization p : ℝ) + 1) := by
  rw [D,Nat.card_divisors hn.ne',Nat.cast_prod,Real.log_prod (by intros; positivity)]
  simp

private theorem small {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hl : 1 ≤ log n) (hl' : log (1 / log 2 + 1) ≤ log (log n)) :
    log ((n.factorization p : ℝ) + 1) ≤ 2 * log (log n) := by
  have a : (n.factorization p : ℝ) * log 2 ≤ log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _).trans
      (Nat.le_of_dvd hn (Nat.ordProj_dvd n p))
  have b := (le_div_iff₀ log2pos).mpr a
  have h2 := log2pos
  have l : 0 < log n := by linarith
  calc
    _ ≤ log (log n * (1 / log 2 + 1)) := Real.log_le_log (by positivity) (by
      rw [mul_add,mul_one,← mul_div_assoc,mul_one]
      exact add_le_add b hl)
    _ ≤ _ := by rw [Real.log_mul l.ne' (by positivity)]; linarith

private theorem split_primes {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 1 ≤ y)
    (hl : 1 ≤ log n) (hl' : log (1 / log 2 + 1) ≤ log (log n)) :
    log (D n) * log y ≤ log 2 * log n + y * (2 * log (log n) * log y) := by
  have yy := Real.log_nonneg hy
  have yl : 0 < y := by linarith
  let s := n.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ y
  have card : (s.card : ℝ) ≤ y := by
    have h : s ⊆ Ioc 0 ⌊y⌋₊ := fun p hp => mem_Ioc.mpr
      ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos,
        Nat.le_floor (mem_filter.mp hp).2⟩
    apply le_trans _ (Nat.floor_le yl.le)
    exact_mod_cast (show s.card ≤ ⌊y⌋₊ by simpa using card_le_card h)
  rw [log_D hn,sum_mul]
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (log 2 * (n.factorization p * log (p:ℝ)) +
        if (p:ℝ) ≤ y then 2 * log (log n) * log y else 0) := by
      refine sum_le_sum fun p hp => ?_
      have lp := Real.log_natCast_nonneg p
      have l2 := log2pos
      split
      · exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (small hn hp hl hl') yy)
      rename_i gt
      rw [add_zero,mul_left_comm,mul_comm (log 2) (log _),← mul_assoc]
      have e : log ((n.factorization p : ℝ) + 1) ≤ (n.factorization p : ℝ) * log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast
          (Nat.lt_two_pow_self : n.factorization p < 2 ^ n.factorization p))
      calc
        _ ≤ (n.factorization p : ℝ) * log 2 * log (p:ℝ) :=
          mul_le_mul e (Real.log_le_log yl (le_of_not_ge gt)) yy (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,log_factorization hn,← sum_filter,sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right card
        (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl)) yy))

private theorem explicit_bound {n : ℕ} (hn : 0 < n) (hl : 1 ≤ log n)
    (hl' : log (1 / log 2 + 1) ≤ log (log n))
    (L : ℝ) (e : L = log (log n)) (hL : 1 ≤ L) (h : 0 < L - 3 * log L) :
    log (D n) * (L - 3 * log L) ≤ (log 2 + 2/L) * log n := by
  have lp : 0 < L := by linarith
  have np : 0 < log n := by linarith
  let y := log n / L^3
  have yp : 0 < y := by unfold y; positivity
  have ly : log y = L - 3 * log L := by
    unfold y
    rw [Real.log_div np.ne' (by positivity),Real.log_pow,← e]
    norm_num
  have hy : 1 ≤ y := (Real.log_le_log_iff one_pos yp).mp (by rw [log_one,ly]; linarith)
  rw [← ly]
  apply (split_primes hn hy hl hl').trans
  rw [← e,add_mul]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ y * (2 * L * L) := by
      gcongr
      linarith [Real.log_nonneg hL]
    _ = _ := by unfold y; field_simp

theorem divisor_upper {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, log (D n) * log (log n) ≤ (log 2 + δ) * log n := by
  have hlim : Tendsto (fun x : ℝ => (log 2 + 2/x) / (1 - 3*(log x / x)))
      atTop (nhds (log 2)) := by
    simpa [Pi.div_def] using ((tendsto_const_nhds (x := log 2)).add (tendsto_id.const_div_atTop 2)).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub (logRatio.const_mul 3)) (by norm_num)
  filter_upwards [eventually_gt_atTop 0, logNat.eventually (eventually_ge_atTop 1),
    logLogNat.eventually (eventually_ge_atTop (log (1/log 2 + 1))),
    logLogNat.eventually (eventually_ge_atTop 1),
    (logRatio.comp logLogNat).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)),
    (hlim.comp logLogNat).eventually (gt_mem_nhds (by linarith : log 2 < log 2 + δ))]
    with n hn hl hl' hL a b
  let L := log (log n)
  change log L / L < 1/3 at a
  change (log 2 + 2/L) / (1 - 3*(log L / L)) < log 2 + δ at b
  change 1 ≤ L at hL
  have lp : 0 < L := by linarith
  have pos : 0 < 1 - 3*(log L / L) := by linarith
  have eq : L * (1 - 3*(log L/L)) = L - 3*log L := by field_simp
  have e := explicit_bound hn hl hl' L rfl hL (eq ▸ mul_pos lp pos)
  apply le_of_mul_le_mul_right _ pos
  change log (D n) * L * _ ≤ _
  rw [mul_assoc,eq,mul_right_comm (log 2 + δ)]
  exact e.trans (mul_le_mul_of_nonneg_right ((div_lt_iff₀ pos).mp b).le
    (Real.log_natCast_nonneg _))

end Coefficients
