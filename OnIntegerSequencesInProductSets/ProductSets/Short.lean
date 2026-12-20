module

public import ProductSets.Growth
public import ProductSets.Cuts

@[expose] public section

/-! # Short starting shifts and a linear factor -/
namespace ProductSets
open Polynomial Filter Finset Real Chebyshev
open scoped Classical

theorem log_small {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, log n ≤ ε * √(n : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).bound h)] with n hn
  simpa only [← sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg n),
    abs_of_nonneg (sqrt_nonneg _)] using hn

private theorem theta_gap :
    ∀ᶠ n : ℕ in atTop, n * log 2 / 4 ≤
      ∑ p ∈ n.primesLE \ (n/16).primesLE, log p := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [log_small (show 0 < log 2 / 16 by positivity),
    eventually_ge_atTop 2] with n hn h
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.div_le_self n 16)),
    ← theta_eq_sum_primesLE_log, ← theta_eq_sum_primesLE_log]
  have low := theta_ge n
  have top := theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (n/16))
  rw [show log 4 = 2 * log 2 by rw [show (4 : ℝ) = 2^2 by norm_num,log_pow]; norm_num] at top
  have d : ((n/16 : ℕ) : ℝ) ≤ n/16 := by exact_mod_cast
    (Nat.cast_div_le (α := ℝ) (m := n) (n := 16))
  have h' : (2 : ℝ) ≤ n := by exact_mod_cast h
  have e := log_le_log (by positivity : (0 : ℝ) < n + 1)
    (show (n : ℝ) + 1 ≤ n ^ 2 by nlinarith)
  rw [log_pow,Nat.cast_ofNat] at e
  have s : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have t := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (n : ℝ))
  rw [← mul_assoc, mul_right_comm, Real.mul_self_sqrt (by positivity)] at t
  nlinarith only [t,e,low,top,mul_le_mul_of_nonneg_left d pos.le,
    le_mul_of_one_le_left (log_natCast_nonneg n) s,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pos.le]

theorem avoid_lc {f : ℤ[X]} (hf : f ≠ 0) {p : ℕ} (h : f.leadingCoeff.natAbs < p) :
    ¬ (p : ℤ) ∣ f.leadingCoeff :=
  fun d => h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf))
    (Int.natCast_dvd.mp d))

theorem linear_hit {f : ℤ[X]} (h : f.natDegree = 1) (a : ℕ) {p : ℕ}
    (hp : p.Prime) (hl : f.leadingCoeff.natAbs < p) :
    ∃ i < p, p ∣ (f.eval ((a + i : ℕ) : ℤ)).natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  have ne : f ≠ 0 := by intro e; simp [e] at h
  have lc : Int.castRingHom (ZMod p) f.leadingCoeff ≠ 0 := by
    rw [Int.coe_castRingHom,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact avoid_lc ne hl
  obtain ⟨z,hz⟩ := exists_root_of_degree_eq_one
    ((degree_map_eq_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod p)) lc).trans
      (by rw [degree_eq_natDegree ne,h]; rfl))
  refine ⟨(z-a).val,ZMod.val_lt _,?_⟩
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) _ = 0
  rw [← eval_map_apply]
  simpa using (show eval z (f.map (Int.castRingHom (ZMod p))) = 0 from hz)

theorem cover_cost {ι : Type*} (T : Finset ℕ) (E : Finset ι) (v : ι → ℕ)
    (pr : ∀ p ∈ T, Nat.Prime p) (cover : ∀ p ∈ T, ∃ i ∈ E, p ∣ v i)
    {H : ℝ} (cost : ∀ i ∈ E, v i ≠ 0 ∧ log (v i) ≤ H) :
    ∑ p ∈ T, log p ≤ E.card * H := by
  have dv : ∏ p ∈ T, p ∣ ∏ i ∈ E, v i := by
    apply prod_dvd_of_isRelPrime
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne)
    · intro p hp
      obtain ⟨i,hi,d⟩ := cover p hp
      exact d.trans (dvd_prod_of_mem v hi)
  have h := Nat.le_of_dvd (prod_pos fun i hi => Nat.pos_of_ne_zero (cost i hi).1) dv
  have e := log_le_log (Nat.cast_pos.mpr (prod_pos fun p hp => (pr p hp).pos))
    (Nat.cast_le.mpr h)
  rw [Nat.cast_prod,Nat.cast_prod,log_prod (fun p hp => Nat.cast_ne_zero.mpr (pr p hp).ne_zero),
    log_prod (fun i hi => Nat.cast_ne_zero.mpr (cost i hi).1)] at e
  apply e.trans
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => (cost i hi).2

/-- A block of R consecutive values following r. -/
def Block (P : ℤ[X]) (B : Finset ℂ) (r R : ℕ) : Prop :=
  ∀ n : ℕ, r < n → n ≤ r + R → InProduct B ((P.eval (n : ℤ) : ℤ) : ℂ)

/-- A useful form of Lemma 2.7 and the acyclicity argument of Theorem 2.8. -/
theorem sparse_block {P : ℤ[X]} (hP : P ≠ 0) {B : Finset ℂ} {r R : ℕ}
    (hb : Block P B r R) {a S k : ℕ} (ha : r < a) (hs : a + S ≤ r + R + 1)
    (E : Finset ℕ) (sub : E ⊆ range S)
    (wit : ∀ i ∈ E, ∃ p : ℕ, p.Prime ∧ P.leadingCoeff.natAbs < p ∧ S < k*p ∧
      p ∣ (P.eval ((a+i : ℕ) : ℤ)).natAbs) :
    E.card ≤ P.natDegree * k * (2 * B.card - 1) := by
  apply product_bound B E (fun i => P.eval ((a+i : ℕ) : ℤ))
  · intro i hi
    have := mem_range.mp (sub hi)
    exact hb (a+i) (by omega) (by omega)
  intro T ht h
  obtain ⟨i,hi⟩ := h
  obtain ⟨p,hp,hl,le,dv⟩ := wit i (ht hi)
  refine ⟨p,hp,⟨i,hi,Int.natCast_dvd.mpr dv⟩,?_⟩
  have count := root_count hp (avoid_lc hP hl) a 1 0 S hp.not_dvd_one (k := 1) zero_lt_one (.inl rfl)
  rw [pow_one] at count
  refine le_trans (card_le_card ?_) (count.trans
    (Nat.mul_le_mul (rho_le hp P) ((Nat.div_lt_iff_lt_mul hp.pos).mpr le)))
  intro j hj
  obtain ⟨hj,d⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨sub (ht hj),by simpa [point] using Int.natCast_dvd.mp d⟩

theorem short_log {γ : ℝ} (hg : 1 < γ) {r R : ℕ} (hR : 2 ≤ R)
    (hr : (r : ℝ) ≤ (R : ℝ)^γ) :
    log ((r+R : ℕ) : ℝ) ≤ (γ+1) * log R := by
  have rp : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hp : 0 < (R : ℝ) := by linarith
  have a := self_le_rpow_of_one_le (by linarith : (1 : ℝ) ≤ R) hg.le
  apply le_trans (log_le_log (by positivity) (show ((r+R : ℕ) : ℝ) ≤ 2*(R : ℝ)^γ by
    push_cast; linarith))
  rw [log_mul (by norm_num) (by positivity),log_rpow hp]
  linarith [log_le_log (by norm_num : (0 : ℝ) < 2) rp]

/-- The estimate before solving for R in Theorem 2.8(3).
The prime interval here is (S/16,S] with S = floor(R/2). -/
theorem short_bound {P f : ℤ[X]} (hP : P ≠ 0) (dv : f ∣ P) (hd : f.natDegree = 1)
    {γ : ℝ} (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (r : ℕ) (B : Finset ℂ),
      (r : ℝ) ≤ (R : ℝ)^γ → Block P B r R → (R : ℝ) ≤ C * B.card * log R := by
  have hf : f ≠ 0 := by intro e; simp [e] at hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp (growth_window hf 0 (by norm_num : (0 : ℝ) < 1))
  obtain ⟨L,hL⟩ := eventually_atTop.mp theta_gap
  let K := 2 * (γ+1)
  have kp : 0 < K := by unfold K; linarith
  have lp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨12 * ((P.natDegree : ℝ)+1) * 16 * 2 * K / log 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 + N + 2*L +
      32*(P.leadingCoeff.natAbs + f.leadingCoeff.natAbs))] with R hR
  intro r B hr hb
  let S := R / 2
  let a := r + S + 1
  let T := S.primesLE \ (S / 16).primesLE
  let v (i : ℕ) := (f.eval ((a+i : ℕ) : ℤ)).natAbs
  let E := (range S).filter fun i => ∃ p ∈ T, p ∣ v i
  have spec (p) (hp : p ∈ T) : p.Prime ∧ S/16 < p ∧ p ≤ S := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨le,pp⟩ := Nat.mem_primesLE.mp h1
    exact ⟨pp,lt_of_not_ge fun l => h2 (Nat.mem_primesLE.mpr ⟨l,pp⟩),le⟩
  have cover (p) (hp : p ∈ T) : ∃ i ∈ E, p ∣ v i := by
    obtain ⟨pp,l,u⟩ := spec p hp
    obtain ⟨i,hi,hi'⟩ := linear_hit hd a pp (by unfold S at l; omega)
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (hi.trans_le u),p,hp,hi'⟩,hi'⟩
  have cost : (S : ℝ)*log 2 / 4 ≤ E.card * (K * log R) := by
    apply (hL S (by unfold S; omega)).trans
    apply cover_cost T E v (fun p hp => (spec p hp).1) cover
    intro i hi
    have h := mem_range.mp (mem_filter.mp hi).1
    obtain ⟨e,_,top⟩ := hN (r+R) (by omega) (a+i)
      (by unfold a; unfold S; omega) (by unfold a; unfold S at *; omega)
    refine ⟨Int.natAbs_ne_zero.mpr e, top.trans ?_⟩
    rw [hd,Nat.cast_one,one_add_one_eq_two]
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (short_log hg (by omega) hr) (by norm_num)
  have cnt := sparse_block hP hb (a := a) (S := S) (k := 16) (by unfold a; omega)
    (by unfold a S; omega) E (filter_subset _ _) (by
      intro i hi
      obtain ⟨_,p,hp,d⟩ := mem_filter.mp hi
      obtain ⟨pp,l,_⟩ := spec p hp
      refine ⟨p,pp,by unfold S at l; omega,by omega,?_⟩
      rw [← Int.natCast_dvd]
      exact (Int.natCast_dvd.mpr d).trans (eval_dvd dv))
  have le : (E.card : ℝ) ≤ ((P.natDegree : ℝ)+1) * 16 * (2*B.card) := by
    exact_mod_cast cnt.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _))
      (Nat.sub_le _ _))
  have hsr : (R : ℝ) ≤ 3*S := by exact_mod_cast (show R ≤ 3*S by unfold S; omega)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ lp]
  nlinarith only [cost,mul_le_mul_of_nonneg_right hsr lp.le,
    mul_le_mul_of_nonneg_right le (mul_nonneg kp.le (log_natCast_nonneg R))]

/-- Absorb the logarithm of the block length into a logarithm of the set size. -/
theorem move_log {C : ℝ} (hc : 0 < C) :
    ∀ᶠ R : ℕ in atTop, ∀ b : ℕ, (R : ℝ) ≤ C * b * log R →
      (R : ℝ) ≤ 2 * C * b * log b := by
  filter_upwards [log_small (show 0 < 1/C by positivity),eventually_ge_atTop 2] with R h hR
  intro b hb
  have rp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have sp := Real.sqrt_pos.mpr rp
  have le : √(R : ℝ) ≤ b := by
    apply le_of_mul_le_mul_right _ sp
    rw [Real.mul_self_sqrt rp.le]
    exact hb.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C * b)).trans
      (by field_simp; exact le_rfl))
  have e := log_le_log sp le
  rw [log_sqrt rp.le] at e
  nlinarith only [hb,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C * b)]

end ProductSets
