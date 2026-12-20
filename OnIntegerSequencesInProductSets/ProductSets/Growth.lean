module

public import ProductSets.Smooth
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

/-! # Uniform growth estimates on a subinterval of a block -/
namespace ProductSets
open Polynomial Filter Real
open scoped Topology

theorem log_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_growth {f : ℤ[X]} (hf : f ≠ 0) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, f.eval (n : ℤ) ≠ 0 ∧
      |log (f.eval (n : ℤ)).natAbs - f.natDegree * log n| ≤ C := by
  let P := f.map (Int.castRingHom ℝ)
  have inj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have lc : P.leadingCoeff ≠ 0 := by
    rw [show P.leadingCoeff = _ from leadingCoeff_map_of_injective inj f]
    exact (map_ne_zero_of_mem_nonZeroDivisors _ inj (mem_nonZeroDivisors_of_ne_zero
      (leadingCoeff_ne_zero.mpr hf)))
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_ne_zero lc (pow_ne_zero _ hx.ne'))).mp P.isEquivalent_atTop_lead
  have ht' := ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp ht'
  refine ⟨1 + |log P.leadingCoeff|, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ht'.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hl.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1))] with n hn hp hb
  let x := P.eval (n : ℝ)
  let y := P.leadingCoeff * (n : ℝ)^P.natDegree
  change 0 < x / y at hp
  have hx : x ≠ 0 := left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hp.ne' :
    x * y⁻¹ ≠ 0)
  have eq : x = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    simp [x,P]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine ⟨fun h => hx (by rw [eq,h,Int.cast_zero]), ?_⟩
  change log (x / y) ∈ Metric.ball (log 1) 1 at hb
  rw [Metric.mem_ball,Real.dist_eq,log_one,sub_zero,log_div hx (by unfold y; positivity)] at hb
  have ey : log y = log P.leadingCoeff + f.natDegree * log n := by
    rw [log_mul lc (pow_ne_zero _ hn'), log_pow, natDegree_map_eq_of_injective inj]
  have ex : log (f.eval (n : ℤ)).natAbs = log x := by
    rw [eq, ← log_abs ((f.eval (n : ℤ) : ℤ) : ℝ)]
    congr 1
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [ex]
  rw [ey] at hb
  exact abs_le.mpr (by
    have := abs_le.mp hb.le
    constructor <;> linarith [le_abs_self (log P.leadingCoeff),neg_le_abs (log P.leadingCoeff)])

theorem growth_window {f : ℤ[X]} (hf : f ≠ 0) (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ 8 * n → n ≤ X →
      f.eval (n : ℤ) ≠ 0 ∧
      D + (f.natDegree - δ : ℝ) * log X ≤ log (f.eval (n : ℤ)).natAbs ∧
      log (f.eval (n : ℤ)).natAbs ≤ ((f.natDegree : ℝ) + 1) * log X := by
  obtain ⟨C,hc⟩ := log_growth hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  filter_upwards [eventually_ge_atTop (8 * (N+1)), log_top.eventually (eventually_ge_atTop C),
    log_top.eventually (eventually_ge_atTop ((D + f.natDegree * log 8 + C) / δ))]
      with X hx h1 h2
  intro n hn h
  obtain ⟨ne,b⟩ := hN n (by omega)
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lo := log_le_log (by exact_mod_cast (show 0 < X by omega) : (0 : ℝ) < X)
    (show (X : ℝ) ≤ 8 * n by exact_mod_cast hn)
  rw [log_mul (by norm_num) np.ne'] at lo
  have hi := log_le_log np (Nat.cast_le.mpr h)
  obtain ⟨l,u⟩ := abs_le.mp b
  have dn := Nat.cast_nonneg (α := ℝ) f.natDegree
  refine ⟨ne,?_,?_⟩
  · nlinarith only [l, (div_le_iff₀ hδ).mp h2, mul_le_mul_of_nonneg_left lo dn]
  · nlinarith only [u, h1, mul_le_mul_of_nonneg_left hi dn]

theorem pi_small {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, (R.primeCounting : ℝ) ≤ ε * R := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)),
    log_top.eventually (eventually_ge_atTop ((log 4 + 1) / ε)), eventually_ge_atTop 2]
    with R hr he hR
  rw [Nat.floor_natCast] at hr
  have l := log_pos (show (1 : ℝ) < R by exact_mod_cast (show 1 < R by omega))
  apply hr.trans
  rw [div_le_iff₀ l]
  nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp he) (Nat.cast_nonneg (α := ℝ) R)]

theorem window {M : ℕ} (hm : 0 < M) (c : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ r : ℕ, ∃ t S : ℕ, 0 < S ∧ S ≤ R ∧ R ≤ 8 * M * S ∧
      ∀ i ∈ Finset.range S, r < point c M t i ∧ point c M t i ≤ r + R ∧
        r + R ≤ 8 * point c M t i := by
  filter_upwards [eventually_ge_atTop (8 * M + 2 * c)] with R hR
  intro r
  let S := R / (4*M)
  have s₁ : S * (4*M) ≤ R := Nat.div_mul_le_self _ _
  have s₂ : R < S * (4*M) + 4*M := Nat.lt_div_mul_add (by omega)
  have r₁ := Nat.div_mul_le_self r M
  have r₂ := Nat.lt_div_mul_add (a := r) hm
  refine ⟨r / M + S + 1,S,Nat.div_pos (by omega) (by omega),Nat.div_le_self _ _,
    by nlinarith,?_⟩
  intro i hi
  have e := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hm
  unfold point
  constructor
  · nlinarith
  constructor <;> nlinarith

end ProductSets
