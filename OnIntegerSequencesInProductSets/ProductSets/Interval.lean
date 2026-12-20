module

public import ProductSets.Polynomial

@[expose] public section

/-! # The interval (R/2, R] in Lemma 2.5 and Corollary 2.6 -/
namespace ProductSets
open Polynomial Finset Real Chebyshev Filter
open scoped Classical

private theorem binom_cost {n : ℕ} (hn : 4 ≤ n) :
    log n.centralBinom ≤ (Nat.sqrt (2*n) : ℝ) * log (2*n) +
      log 4 * (2*n/3) + ∑ p ∈ (2*n).primesLE \ n.primesLE, log p := by
  let T := (2*n).primesLE
  let f (p : ℕ) := (n.centralBinom.factorization p : ℝ) * log p
  have supp : n.centralBinom.factorization.support ⊆ T := by
    intro p hp
    have h := Finsupp.mem_support_iff.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt (fun l =>
      h (Nat.factorization_centralBinom_eq_zero_of_two_mul_lt l)),
      (Nat.mem_primeFactors.mp hp).1⟩
  let S := T.filter fun p => p ≤ Nat.sqrt (2*n)
  let U := (2*n/3).primesLE
  let V := T \ n.primesLE
  have su : U ⊆ T := Nat.primesLE_mono (Nat.div_le_self _ _)
  have spec (p) (hp : p ∈ T) : f p ≤
      (if p ∈ S then log (2*(n : ℝ)) else 0) +
      (if p ∈ U then log p else 0) + (if p ∈ V then log p else 0) := by
    have pp := (Nat.mem_primesLE.mp hp).2
    have lp := log_natCast_nonneg p
    by_cases hs : p ∈ S
    · have div : p ^ n.centralBinom.factorization p ≤ 2*n :=
        Nat.pow_factorization_choose_le (by omega)
      have h := log_le_log (Nat.cast_pos.mpr (pow_pos pp.pos _)) (Nat.cast_le.mpr div)
      rw [Nat.cast_pow, log_pow,Nat.cast_mul,Nat.cast_ofNat] at h
      rw [ite_eq_left hs]
      exact h.trans ((le_add_of_nonneg_right (by split <;> positivity)).trans
        (le_add_of_nonneg_right (by split <;> positivity)))
    have sq : 2*n < p^2 := by
      rw [sq]
      exact Nat.sqrt_lt.mp (lt_of_not_ge fun l => hs (mem_filter.mpr ⟨hp,l⟩))
    have e : f p ≤ log p := mul_le_of_le_one_left lp
      (by exact_mod_cast (show n.centralBinom.factorization p ≤ 1 from
        Nat.factorization_choose_le_one sq))
    rw [ite_eq_right hs, zero_add]
    by_cases hu : p ∈ U
    · rw [ite_eq_left hu]; exact e.trans (le_add_of_nonneg_right (by split <;> positivity))
    rw [ite_eq_right hu,zero_add]
    split
    · exact e
    next hv =>
      have l : p ≤ n := by
        by_contra h
        exact hv (mem_sdiff.mpr ⟨hp,fun he => h (Nat.mem_primesLE.mp he).1⟩)
      have big : 2*n/3 < p := lt_of_not_ge fun h => hu (Nat.mem_primesLE.mpr ⟨h,pp⟩)
      simp [f,Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (show 2 < n by omega) l (by omega)]
  have s : S.card ≤ Nat.sqrt (2*n) := by
    apply le_trans (card_le_card (t := Icc 1 (Nat.sqrt (2*n))) ?_) (by simp)
    intro p hp
    obtain ⟨h,l⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h).2.pos,l⟩
  have u : ∑ p ∈ U, log p ≤ log 4 * (2*n/3) := by
    unfold U
    rw [← theta_eq_sum_primesLE_log]
    apply (theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.cast_div_le (α := ℝ)
      (m := 2*n) (n := 3))) (log_nonneg (by norm_num))
  rw [log_nat_eq_sum_factorization,Finsupp.sum_of_support_subset _ supp _ (by simp)]
  apply le_trans (sum_le_sum spec)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr (show S ⊆ T from filter_subset _ _),inter_eq_right.mpr su,
    inter_eq_right.mpr (show V ⊆ T from sdiff_subset), sum_const,nsmul_eq_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s)
    (log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega)))) u) le_rfl

private theorem half_interval :
    ∀ᶠ n : ℕ in atTop, n * log 4 / 6 ≤ ∑ p ∈ (2*n).primesLE \ n.primesLE, log p := by
  have lp := log_pos (by norm_num : (1 : ℝ) < 4)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (log_small (show 0 < log 4 / 24 by positivity))
  filter_upwards [eventually_ge_atTop (N+4)] with n hn
  have h : 4 ≤ n := by omega
  have hh := log_le_log (by positivity : (0 : ℝ) < ((4^n : ℕ) : ℝ))
    (Nat.cast_le.mpr (Nat.four_pow_lt_mul_centralBinom n h).le)
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,log_pow,log_mul (by positivity)
    (Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne')] at hh
  have e := hN (2*n) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at e
  have b := mul_le_mul_of_nonneg_left e (sqrt_nonneg (2*n))
  rw [← mul_assoc,mul_right_comm,mul_self_sqrt (by positivity)] at b
  have s : (Nat.sqrt (2*n) : ℝ) ≤ √(2*n) := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le (2*n)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have t := mul_le_mul_of_nonneg_right s (log_nonneg (by linarith : (1 : ℝ) ≤ 2*n))
  have r := log_le_log (by positivity : (0 : ℝ) < n) (show (n : ℝ) ≤ 2*n by linarith)
  have s1 : 1 ≤ √(2*n : ℝ) := one_le_sqrt.mpr (by linarith)
  nlinarith only [binom_cost h,hh,b,t,r,le_mul_of_one_le_left (log_nonneg (by linarith : (1 : ℝ) ≤ 2*n)) s1]


/-- The distinct nonzero block values with a prime factor in (R/2,R]. -/
noncomputable def intervalValues (P : ℤ[X]) (r R : ℕ) : Finset ℤ :=
  (((range R).image fun i => P.eval ((r+1+i : ℕ) : ℤ)).erase 0).filter
    fun z => ∃ p : ℕ, p.Prime ∧ R < 2*p ∧ p ≤ R ∧ (p : ℤ) ∣ z

private theorem trimmed (N : ℕ) :
    ∀ᶠ R : ℕ in atTop, (R : ℝ)*log 4/36 ≤
      ∑ p ∈ ((2*(R/2)).primesLE \ (R/2).primesLE) with p ≤ R-N, log p := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp half_interval
  have lp := log_pos (by norm_num : (1 : ℝ) < 4)
  filter_upwards [eventually_ge_atTop (2*L+2),log_small (by norm_num : (0 : ℝ) < 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((36*N/log 4)^2 : ℝ))]
    with R hR hl hv
  let T := (2*(R/2)).primesLE \ (R/2).primesLE
  let U := T.filter fun p => ¬p ≤ R-N
  have sub : U ⊆ Ioc (R-N) R := by
    intro p h
    obtain ⟨h,l⟩ := mem_filter.mp h
    have := (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).1
    exact mem_Ioc.mpr (by omega)
  have c : U.card ≤ N := (card_le_card sub).trans (by rw [Nat.card_Ioc]; omega)
  have cost : ∑ p ∈ U, log p ≤ R * log 4 / 36 := by
    have b : ∑ p ∈ U, log p ≤ ∑ _ ∈ U, log R := sum_le_sum fun p hp =>
      log_le_log (by exact_mod_cast (show 0 < p from
        Nat.zero_lt_of_lt (mem_Ioc.mp (sub hp)).1)) (by exact_mod_cast (mem_Ioc.mp (sub hp)).2)
    rw [sum_const,nsmul_eq_mul] at b
    have sq := (Real.le_sqrt (by positivity) (by positivity)).mpr hv
    have h := (div_le_iff₀ lp).mp sq
    rw [one_mul] at hl
    have eq := mul_le_mul_of_nonneg_right h (sqrt_nonneg R)
    rw [mul_right_comm (√(R : ℝ)),mul_self_sqrt (by positivity)] at eq
    nlinarith only [eq,b,mul_le_mul (Nat.cast_le.mpr c) hl (log_natCast_nonneg R)
      (Nat.cast_nonneg N)]
  have a := hL (R/2) (by omega)
  rw [← sum_filter_add_sum_filter_not T (fun p => p ≤ R-N)] at a
  have le : (R : ℝ) ≤ 3*((R/2 : ℕ) : ℝ) :=
    by exact_mod_cast (show R ≤ 3*(R/2) by omega)
  unfold U at cost
  nlinarith only [cost,a,mul_le_mul_of_nonneg_right le lp.le]

/-- Lemma 2.5 and Corollary 2.6, allowing additional factors of any degree. -/
theorem corollary_2_6 {P f : ℤ[X]} (hP : P ≠ 0) (dv : f ∣ P) (hd : f.natDegree = 1)
    {γ : ℝ} (hg : 1 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ r : ℕ, (r : ℝ) ≤ (R : ℝ)^γ →
      c * R / log R < (intervalValues P r R).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (growth_window hP 0 (by norm_num : (0 : ℝ) < 1))
  let K := ((P.natDegree : ℝ)+1)*(γ+1)
  have gp : 0 < γ := by linarith
  have kp : 0 < K := by unfold K; positivity
  have lp := log_pos (by norm_num : (1 : ℝ) < 4)
  let F := fun n : ℕ => (P.eval (n : ℤ)).natAbs
  let M := (range N).sup F
  refine ⟨log 4 / (72*K),by positivity,?_⟩
  filter_upwards [trimmed N, eventually_ge_atTop (M+2), eventually_ge_atTop (2+2*f.leadingCoeff.natAbs)]
    with R hR hM hl
  intro r hr
  let E := intervalValues P r R
  let T := ((2*(R/2)).primesLE \ (R/2).primesLE).filter (· ≤ R-N)
  have spec (p) (hp : p ∈ T) : p.Prime ∧ R < 2*p ∧ p ≤ R-N := by
    obtain ⟨h,h1⟩ := mem_filter.mp hp
    obtain ⟨h,h2⟩ := mem_sdiff.mp h
    have pp := (Nat.mem_primesLE.mp h).2
    have := lt_of_not_ge fun l => h2 (Nat.mem_primesLE.mpr ⟨l,pp⟩)
    exact ⟨pp,by omega,h1⟩
  have cover (p) (hp : p ∈ T) : ∃ z ∈ E, p ∣ z.natAbs := by
    obtain ⟨pp,h1,h2⟩ := spec p hp
    obtain ⟨i,hi,d⟩ := linear_hit hd (r+1+N) pp (by omega)
    let x := r+1+N+i
    have nz := (hN x (by unfold x; omega) x (by omega) le_rfl).1
    have dd : (p : ℤ) ∣ P.eval (x : ℤ) := (Int.natCast_dvd.mpr d).trans (eval_dvd dv)
    refine ⟨P.eval (x : ℤ),mem_filter.mpr ⟨mem_erase.mpr ⟨nz,?_⟩,
      p,pp,h1,by omega,dd⟩,Int.natCast_dvd.mp dd⟩
    exact mem_image.mpr ⟨N+i,mem_range.mpr (by omega),by simp [x,add_assoc]⟩
  have bound (z : ℤ) (hz : z ∈ E) : z.natAbs ≠ 0 ∧ log z.natAbs ≤ K * log R := by
    obtain ⟨hz,_⟩ := mem_filter.mp hz
    obtain ⟨nz,hi⟩ := mem_erase.mp hz
    obtain ⟨i,hidx,rfl⟩ := mem_image.mp hi
    have lt := mem_range.mp hidx
    refine ⟨Int.natAbs_ne_zero.mpr nz,?_⟩
    let x := r+1+i
    by_cases big : N ≤ x
    · apply (hN x big x (by omega) le_rfl).2.2.trans
      unfold K
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((log_le_log (by positivity : (0 : ℝ) < x)
        (Nat.cast_le.mpr (show x ≤ r+R by unfold x; omega))).trans
        (short_log hg (by omega) hr)) (by positivity)
    · have small : F x ≤ M := le_sup (f := F) (mem_range.mpr (lt_of_not_ge big))
      have pos : 0 < F x := Int.natAbs_pos.mpr nz
      have le : (1 : ℝ) ≤ K := one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
      exact (log_le_log (Nat.cast_pos.mpr pos)
        (Nat.cast_le.mpr (show F x ≤ R by omega))).trans
        (le_mul_of_one_le_left (log_natCast_nonneg _) le)
  have top := hR.trans (cover_cost T E Int.natAbs (fun p hp => (spec p hp).1) cover bound)
  have rl := log_pos (by exact_mod_cast (show 1 < R by omega) : (1 : ℝ) < R)
  rw [div_lt_iff₀ rl,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  change _ < (E.card : ℝ) * _ * _
  nlinarith only [top,mul_pos (by exact_mod_cast (show 0 < R by omega) : (0 : ℝ) < R) lp]

end ProductSets
