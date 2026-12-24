import Sumsets.Fast

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

def stop (i : ℕ) := Q i + 1

theorem fast_blocks {L : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hl : Monotone L) (hu : ∀ i, L i ≤ Q i)
    (hg : ∀ᶠ i in atTop, Q i * 2^i ≤ L (i+1)) (h : Relative L stop c) :
    Universal (bands L stop) 0 (1-c) ∧ Universal (bands L stop)ᶜ c 1 := by
  have hr : Monotone stop := fun _ _ he => Nat.succ_le_succ (Qmono.monotone he)
  have gap : ∀ᶠ i in atTop, stop i ≤ L (i+1) := by
    filter_upwards [hg,eventually_ge_atTop 1] with i hi hp
    exact le_trans (show Q i < Q i * 2^i from
      lt_mul_of_one_lt_right (Qpos _) (one_lt_pow₀ (by decide) (by omega))) hi
  have ht : Tendsto L atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_atTop_mono' _ (gap.mono fun i hi => le_trans (Nat.le_succ _) hi) Qmono.tendsto_atTop
  apply separated (pattern ht hl hr (gap.mono fun i hi => ⟨(hu i).trans (Nat.le_succ _),hi⟩)) hc hc' h
  have small' : Tendsto (fun i : ℕ => (2:ℝ)/2^i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small'
  · filter_upwards with i using div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [hg,gap] with i hi hi'
  have hp : 0 < L (i+1) := (Nat.succ_pos _).trans_le hi'
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < L (i+1)) (by positivity)]
  have hq := Qpos i
  exact_mod_cast (show stop i * 2^i ≤ 2*L (i+1) by
    unfold stop
    apply (Nat.mul_le_mul_right _ (show Q i + 1 ≤ 2*Q i by omega)).trans
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hi)

theorem fixed_fraction {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    let S := bands (fun i => ⌈c*Q i⌉₊) stop
    Universal S 0 (1-c) ∧ Universal Sᶜ c 1 := by
  let L := fun i => ⌈c*Q i⌉₊
  apply fast_blocks hc.le hc'
  · exact fun _ _ hij => Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Qmono.monotone hij)) hc.le)
  · exact fun i => Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hc')
  · have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop hc
    filter_upwards [(ht.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop 1)] with i hi
    have hh : 1 ≤ c * 2^(i+1) := hi
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil _)
    rw [Qstep]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (Q i:ℝ)*2^i by positivity)]
  · have ht : Tendsto stop atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ (Q i)) Qmono.tendsto_atTop
    apply approx (tendsto_const_nhds (x:=c)) ((small 2).comp ht)
    filter_upwards with i
    have hp : (0:ℝ) < stop i := Nat.cast_pos.mpr (Nat.succ_pos _)
    simp only [Function.comp_apply]
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    unfold stop; rw [Nat.cast_succ,abs_le]
    constructor <;> linarith [Nat.le_ceil (c*Q i),
      Nat.ceil_lt_add_one (by positivity : 0 ≤ c*Q i)]

theorem extreme : ∃ A, Universal A 0 1 := by
  let L : ℕ → ℕ := fun i : ℕ => 2^(i^2-i)
  have eq (i : ℕ) : Q i = L i * 2^i := by
    unfold Q L; rw [← pow_add,Nat.sub_add_cancel (by nlinarith : i ≤ i^2)]
  have mono : Monotone L := by
    apply monotone_nat_of_le_succ
    intro i
    apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    have : i ≤ i^2 := by nlinarith
    rw [show (i+1)^2 = i^2+i+(i+1) by ring]
    omega
  have g (i : ℕ) : Q i * 2^i ≤ L (i+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(i+1) by positivity)
    rw [← eq,Qstep]
  have h : Relative L stop 0 := by
    have ht : Tendsto (fun i : ℕ => (1:ℝ)/2^i) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · intro i; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    intro i
    have hp : 0 < stop i := Nat.succ_pos _
    rw [div_le_div_iff₀ (by positivity : (0:ℝ)<stop i) (by positivity),one_mul]
    exact_mod_cast (show L i * 2^i ≤ stop i by rw [← eq]; exact Nat.le_succ _)
  exact ⟨bands L stop,by simpa using (fast_blocks le_rfl zero_le_one mono
    (fun i => by rw [eq]; exact Nat.le_mul_of_pos_right _ (by positivity))
    (Eventually.of_forall g) h).1⟩

end Sumsets
