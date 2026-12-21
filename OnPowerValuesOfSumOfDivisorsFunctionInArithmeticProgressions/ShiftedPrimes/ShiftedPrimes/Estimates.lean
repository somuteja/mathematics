module

public import ShiftedPrimes.Incidence
import PrimeNumberTheoremAnd.Consequences
import PrimeNumberTheoremAnd.IEANTN.Mertens

/-! Prime number theorem on the half interval and Mertens' first theorem on the q window. -/

@[expose] public section
open Finset Filter Real Topology Asymptotics
open scoped Classical
noncomputable section
namespace ShiftedPrimes

def count (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

theorem dyadic : ∀ᶠ x : ℝ in atTop, x / log x / 4 ≤ count x - count (x/2) := by
  have hp : Tendsto (fun x => count x / (x/log x)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one (u := count) (v := fun x => x/log x) ?_).mp pi_alt'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne'
  have hs : Tendsto (fun x => count (x/2) / (x/log x)) atTop (𝓝 (1/2)) := by
    have h := hp.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h' := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℝ)) |>.sub
      (Real.tendsto_log_atTop.const_div_atTop (log 2))
    rw [sub_zero] at h'
    have hl := (h.div_const 2).div h' one_ne_zero
    rw [div_one] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hx' : 0 < x := by linarith
    have hx'' := Real.log_pos (show 1 < x by linarith)
    have hn := Real.log_pos (show 1 < x/2 by linarith)
    rw [Real.log_div hx'.ne' (by norm_num)] at hn
    simp only [Pi.div_apply, Function.comp_apply, id_eq, Real.log_div hx'.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    field_simp
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (hp.sub hs).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/4 < 1-1/2))] with x hx h
  change 1/4 < count x / (x/log x) - count (x/2) / (x/log x) at h
  rw [← sub_div, lt_div_iff₀ (div_pos (by linarith) (Real.log_pos hx))] at h
  linarith

theorem window_mass {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∀ᶠ x : ℝ in atTop, (v-u)/2 ≤ ∑ q ∈ window x u v, (1 : ℝ)/q := by
  have huv' := sub_pos.mpr huv
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*(log 4 + 4)/(v-u)))] with x hx hlog
  rw [div_le_iff₀ huv'] at hlog
  have hx' : 0 < x := by linarith
  have hsub : primes (x^u) ⊆ primes (x^v) := by
    intro q hq
    rw [mem_primes (by positivity)] at hq ⊢
    exact ⟨hq.1,hq.2.trans (Real.rpow_le_rpow_of_exponent_le hx.le huv.le)⟩
  have H (t : ℝ) (ht : 0 < t) :
      |(∑ q ∈ primes (x^t), log q/q) - t*log x| ≤ log 4 + 4 := by
    rw [← Real.log_rpow hx']
    exact Mertens.sum_log_prime_div_eq_log (Real.one_le_rpow hx.le ht.le)
  have hlo : (v-u)/2 * log x ≤ ∑ q ∈ window x u v, log q/q := by
    unfold window
    rw [eq_sub_of_add_eq (sum_sdiff (f := fun q : ℕ => log q / q) hsub)]
    linarith [(abs_le.mp (H u hu)).2,(abs_le.mp (H v (hu.trans huv))).1]
  apply le_of_mul_le_mul_right _ (Real.log_pos hx)
  rw [sum_mul]
  refine hlo.trans (sum_le_sum fun q hq => ?_)
  obtain ⟨hp,_,hqx⟩ := (mem_window hx'.le).mp hq
  have hp' : 0 < (q : ℝ) := by exact_mod_cast hp.pos
  have he := Real.log_le_log hp' (hqx.trans
    ((Real.rpow_le_rpow_of_exponent_le hx.le hv.le).trans_eq (Real.rpow_one x)))
  field_simp
  exact he

end ShiftedPrimes
