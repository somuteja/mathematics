module
public import Gaps.Limit

/-! A weighted telescoping identity. Indices n and j start at zero and denote n+1 and j+1
in the paper. Ordered convergence is essential at the alternating endpoint. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Gaps

def term (s n : ℕ) : ℝ := 1 / (n + 1 : ℝ) ^ s
def row (k s n : ℕ) := ∑' m, term s (n + k*m)
def zeta (s : ℕ) := ∑' n, term s n
def OrderedSum (f : ℕ → ℝ) (l : ℝ) := Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 l)
def eta (s : ℕ) := limUnder atTop (fun N => ∑ n ∈ range N, (-1 : ℝ)^n * term s n)
def beta (s : ℕ) := row 4 s 0 - row 4 s 2

lemma term_sum {s : ℕ} (hs : 2 ≤ s) : HasSum (term s) (zeta s) := by
  apply Summable.hasSum
  unfold term; simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hs)

lemma row_sum {s k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (n : ℕ) :
    HasSum (fun m => term s (n + k*m)) (row k s n) := by
  apply Summable.hasSum
  exact (term_sum hs).summable.comp_injective
    (i := fun m => n+k*m) (fun _ _ h => Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel h))

lemma row_nonneg (k s n : ℕ) : 0 ≤ row k s n := by
  unfold row term
  exact tsum_nonneg fun _ => by positivity

lemma row_step {s k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (n : ℕ) :
    row k s n = term s n + row k s (n+k) := by
  have h := (row_sum hk hs n).summable.tsum_eq_zero_add
  simpa [row, mul_add, add_assoc, add_comm, add_left_comm] using h

lemma eta_sum {s : ℕ} (hs : 1 ≤ s) :
    OrderedSum (fun n => (-1)^n * term s n) (eta s) := by
  have ha : Antitone (term s) := by
    intro m n h
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by gcongr) _)
  have h0 : Tendsto (term s) atTop (𝓝 0) := by
    have ht := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    have hp : 0 < (s : ℝ) := by exact_mod_cast hs
    unfold term
    simpa [Function.comp_def, one_div] using (tendsto_rpow_neg_atTop hp).comp ht
  obtain ⟨l, hl⟩ := ha.tendsto_alternating_series_of_tendsto_zero h0
  unfold OrderedSum eta
  rw [hl.limUnder_eq]
  exact hl

private def boundary (k s : ℕ) : ℝ := if s = 2 then 1 / (k : ℝ) else 0

private lemma scaled {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) :
    Tendsto (fun n : ℕ => (n + 1 : ℝ) * row k s n) atTop (𝓝 (boundary k s)) := by
  have hs' : 1 < (s : ℝ) := by exact_mod_cast hs
  have ht := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hr (n : ℕ) : progression k s (n+1) = row k s n := by
    simp [progression, row, term, add_comm, add_left_comm, add_assoc]
  have hl := (proposition_2 (by exact_mod_cast hk : 0 < (k : ℝ)) hs').comp ht
  simp only [Function.comp_def, hr] at hl
  by_cases he : s = 2
  · subst s
    norm_num [boundary] at hl ⊢
    exact hl
  have hp : 0 < (s : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < s by omega))
  have h := ((tendsto_rpow_neg_atTop hp).comp ht).mul hl
  rw [zero_mul] at h
  rw [boundary, ite_eq_right he]
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, ← mul_assoc, ← Real.rpow_add (show 0 < (n : ℝ)+1 by positivity),
    show -((s : ℝ)-2) + (s-1) = 1 by ring, Real.rpow_one]

lemma row_decay {k s : ℕ} (hk : 0 < k) (hs : 3 ≤ s) :
    Tendsto (fun n : ℕ => (n+1 : ℝ) * row k s n) atTop (𝓝 0) := by
  simpa [boundary, show s ≠ 2 by omega] using scaled hk (by omega : 2 ≤ s)

lemma telescope {E : Type} [NormedAddCommGroup E] (b : ℕ → E) (k : ℕ) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun N => ∑ n ∈ range N, (b n - b (n+k))) atTop (𝓝 (∑ j ∈ range k, b j)) := by
  have ht := tendsto_finsetSum (f := fun j n => b (n+j)) (a := fun _ => 0) (range k)
    (fun j _ => hb.comp (tendsto_add_atTop_nat j))
  simp only [sum_const_zero] at ht
  have h := (tendsto_const_nhds (x := ∑ j ∈ range k, b j)).sub ht
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with N
  rw [sum_sub_distrib]
  have he := sum_range_add b k N
  rw [add_comm k N, sum_range_add] at he
  simp_rw [add_comm k] at he
  rw [sub_eq_sub_iff_add_eq_add, add_comm _ (∑ j ∈ range k, b (N+j)), ← he]
  abel

/-- The boundary term at s = 2 is cancelled by the sum of the weights. -/
theorem weighted {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) {x A B : ℝ}
    (hx : ‖x‖ = 1) (hxk : x^k = 1)
    (hc : s = 2 → ∑ j ∈ range k, x^j = 0)
    (ha : OrderedSum (fun n => x^n * term s n) A)
    (hb : OrderedSum (fun n => x^n * term (s-1) n) B) :
    OrderedSum (fun n => x^n * row k s n)
      (A + B/k - (∑ j ∈ range k, x^j * (j+1 : ℝ) * row k s j) / k) := by
  let b (n : ℕ) := x^n * ((n+1 : ℝ) * row k s n - boundary k s)
  have h0 : Tendsto b atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [b, norm_mul, norm_pow, hx, one_pow, one_mul]
    rw [← tendsto_zero_iff_norm_tendsto_zero]
    simpa using (scaled hk hs).sub (tendsto_const_nhds (x := boundary k s))
  have hsum : ∑ j ∈ range k, b j = ∑ j ∈ range k, x^j * (j+1 : ℝ) * row k s j := by
    simp only [b, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_assoc]
    by_cases h : s = 2
    · rw [hc h, zero_mul, sub_zero]
    · simp [boundary, h]
  have ht := telescope b k h0
  rw [hsum] at ht
  unfold OrderedSum at ha hb ⊢
  apply ((ha.add (hb.div_const k)).sub (ht.div_const k)).congr'
  filter_upwards with N
  simp only [div_eq_mul_inv, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  have hterm : term (s-1) n = (n+1 : ℝ) * term s n := by
    unfold term
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ s by omega), pow_succ]
    field_simp
  have hk' : (k : ℝ) ≠ 0 := by positivity
  simp only [b, pow_add, hxk, mul_one, hterm, Nat.cast_add, row_step hk hs n]
  field_simp
  ring

theorem plain {k s : ℕ} (hk : 0 < k) (hs : 3 ≤ s) :
    HasSum (row k s) (zeta s + zeta (s-1)/k -
      (∑ j ∈ range k, (j+1 : ℝ) * row k s j) / k) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (row_nonneg k s)]
  simpa [OrderedSum] using weighted hk (by omega : 2 ≤ s) (x := 1) (A := zeta s)
    (B := zeta (s-1)) (by simp) (by simp) (by omega)
    (by simpa [OrderedSum] using (term_sum (s := s) (by omega)).tendsto_sum_nat)
    (by simpa [OrderedSum] using (term_sum (s := s-1) (by omega)).tendsto_sum_nat)

end Gaps
