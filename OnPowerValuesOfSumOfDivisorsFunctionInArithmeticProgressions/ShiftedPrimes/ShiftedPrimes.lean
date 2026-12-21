import ShiftedPrimes.Average

/-!
# Smooth shifted primes in a fixed progression

Lemma 1 of Somu and Mishra (arXiv:2201.06939v2). The positive constant
depends only on α. All sufficiently large real endpoints are covered.
-/

open Finset Filter Real Topology
open scoped Classical
noncomputable section
namespace ShiftedPrimes

private theorem slack {w : ℝ} (hw : 1 < w) :
    ∀ᶠ x : ℝ in atTop, x+1 < x^w := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hw)).eventually (eventually_ge_atTop 2)] with x hx he
  rw [Real.rpow_sub (by linarith : 0 < x),Real.rpow_one,
    le_div_iff₀ (by linarith : 0 < x)] at he
  linarith

private theorem cutoffs {a : ℕ} {v θ : ℝ} (hv : v < θ) :
    ∀ᶠ x : ℝ in atTop, (a : ℝ)*x^v ≤ (x/2)^θ := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hv)).eventually
      (eventually_ge_atTop ((a : ℝ)*2^θ))] with x hx he
  have hx' : 0 < x := by linarith
  rw [Real.rpow_sub hx', le_div_iff₀ (by positivity)] at he
  rw [Real.div_rpow hx'.le (by norm_num), le_div_iff₀ (by positivity)]
  linarith

private theorem half_error {x C : ℝ} (hx : 6 ≤ x) (hC : 0 < C) :
    C * (x/2) / (log (x/2))^2 ≤ 4 * (C*x / (log x)^2) := by
  have hx' : 0 < x := by linarith
  have hlog := Real.log_pos (show 1 < x by linarith)
  have hlog' := Real.log_pos (show 1 < x/2 by linarith)
  have h : log x ≤ 2 * log (x/2) := by
    rw [Real.log_div hx'.ne' (by norm_num)]
    have h4 := Real.log_le_log (by norm_num : (0 : ℝ) < 2*2) (show 2*2 ≤ x by linarith)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h4
    linarith
  calc
    _ ≤ C*x / (log x / 2)^2 := by gcongr <;> linarith
    _ = _ := by ring

private theorem combine {P S T U V W x C δ : ℝ} (hP : 0 < P) (hx : 6 ≤ x)
    (hd : 0 < δ) (hlog : 80*C*P/δ ≤ log x)
    (hi : U-V ≤ 2*S) (hu : |U-T*W| ≤ C*x/(log x)^2)
    (hv : |V| ≤ 4*(C*x/(log x)^2))
    (ht : x/log x/4 ≤ T) (hw : δ/2/P ≤ W) :
    δ/32 * x/(P*log x) ≤ S := by
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  have herr : 5*(C*x/(log x)^2) ≤ δ/16 * x/(P*log x) := by
    rw [div_le_iff₀ hd] at hlog
    field_simp
    linarith
  have hmain : δ/8 * x/(P*log x) ≤ T*W := by
    rw [show δ/8*x/(P*log x) = x/log x/4 * (δ/2/P) by ring]
    exact mul_le_mul ht hw (by positivity) (le_trans (by positivity) ht)
  have lo := (abs_le.mp hu).1
  have up := (abs_le.mp hv).2
  rw [show δ/32*x/(P*log x) = (δ/8*x/(P*log x))/4 by ring]
  rw [show δ/16*x/(P*log x) = (δ/8*x/(P*log x))/2 by ring] at herr
  linarith

private theorem bound {a b : ℕ} (ha : 0 < a) (hb : b.Coprime a) {u v θ α : ℝ}
    (hu : 0 < u) (huv : u < v) (hvθ : v < θ) (hθ : θ < 1/2)
    (hα : 1 < u+α) (hu3 : 1 < 3*u) (hvα : v ≤ α) :
    ∀ᶠ x : ℝ in atTop, (v-u)/32 * x / ((a.totient : ℝ)*log x) ≤
      (smooth a b x (x^α)).card := by
  obtain ⟨C,hC,h⟩ := average hθ
  filter_upwards [eventually_ge_atTop (6 : ℝ), slack hα, slack hu3, cutoffs (a := a) hvθ,
    (tendsto_rpow_atTop hu).eventually (eventually_ge_atTop (a : ℝ)), dyadic,
    window_mass hu huv (by linarith),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (80*C*a.totient/(v-u)))]
    with x hx hα' hu' hc ha' hp hw hlog
  have hx1 : 1 ≤ x := by linarith
  let Q := window x u v
  have hq (q) (hq : q ∈ Q) : q.Prime ∧ a < q ∧ (a : ℝ)*q ≤ (x/2)^θ := by
    obtain ⟨pq,hlo,hhi⟩ := (mem_window (by linarith : 0 ≤ x)).mp hq
    exact ⟨pq,Nat.cast_lt.mp (ha'.trans_lt hlo),
      (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)).trans hc⟩
  have hhalf := (h ha hb Q (x/2) (by linarith) hq).trans (half_error hx hC)
  have hfull := h ha hb Q x (by linarith) (fun q hq' => by
    obtain ⟨pq,hlo,hhi⟩ := hq q hq'
    exact ⟨pq,hlo,hhi.trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))⟩)
  have hi : total a b Q x - total a b Q (x/2) ≤ 2 * (smooth a b x (x^α)).card :=
    incidence ha hb hx1 ha' hvα hu' hα'
  let shift := count (x/2) * weight a Q
  refine combine (U := total a b Q x - shift) (V := total a b Q (x/2) - shift)
    (T := count x - count (x/2)) (W := weight a Q)
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha)) hx (sub_pos.mpr huv) hlog
    (by linarith) ?_ hhalf hp (weight_lower ha hx1 ha' hw)
  unfold shift
  rw [sub_mul, sub_sub_sub_cancel_right]
  exact hfull

/-- Lemma 1. The cardinality is that of primes p in [x/2,x] congruent to b
modulo a for which every prime factor of p+1 is at most x^α. -/
theorem lemma1 {α : ℝ} (hα : 1/2 < α) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ a : ℕ, 0 < a → ∃ x₁ : ℝ, 0 < x₁ ∧
      ∀ b : ℕ, b.Coprime a → ∀ x : ℝ, x₁ ≤ x →
        γ*x / ((a.totient : ℝ)*log x) ≤ (smooth a b x (x^α)).card := by
  obtain ⟨u,hu,hul⟩ := exists_between (show max (1/3) (1-α) < 1/2 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨v,huv,hvl⟩ := exists_between hul
  obtain ⟨θ,hvθ,hθ⟩ := exists_between hvl
  obtain ⟨hu1,hu2⟩ := max_lt_iff.mp hu
  refine ⟨(v-u)/32, by linarith, ?_⟩
  intro a ha
  have h (b : ℕ) (_ : b ∈ range a) : ∀ᶠ x : ℝ in atTop, b.Coprime a →
      (v-u)/32*x / ((a.totient : ℝ)*log x) ≤ (smooth a b x (x^α)).card := by
    by_cases hb : b.Coprime a
    · exact (bound ha hb (by linarith : 0 < u) huv hvθ hθ (by linarith : 1 < u+α)
        (by linarith) (by linarith)).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hb' => (hb hb').elim
  obtain ⟨X,hX⟩ := eventually_atTop.1 (eventually_all_finset (range a) |>.mpr h)
  refine ⟨max X 1, by simp, ?_⟩
  intro b hb x hx
  have he : b % a ≡ b [MOD a] := by simp [Nat.ModEq]
  have hs : smooth a (b%a) x (x^α) = smooth a b x (x^α) := by
    ext p
    unfold smooth
    rw [mem_filter, mem_filter]
    simp only [Nat.ModEq, Nat.mod_mod]
  rw [← hs]
  exact hX x ((le_max_left ..).trans hx) _ (mem_range.mpr (Nat.mod_lt b ha)) (he.gcd_eq.trans hb)

end ShiftedPrimes
