module
public import Gaps.Corollaries
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Proposition 1. The two variables may both lie on the closed unit disk.
The identity before division also covers y = x^k. -/
@[expose] public section
noncomputable section
open Finset
namespace Gaps

def lerch (y : ℂ) (s : ℕ) (a : ℝ) : ℂ := ∑' m : ℕ, y^m / (m+(a : ℂ))^s
def polylog (s : ℕ) (x : ℂ) := ∑' n : ℕ, x^(n+1) * (term s n : ℂ)
def W (k s : ℕ) (y : ℂ) (n : ℕ) := ∑' m, y^m * (term s (n+k*m) : ℂ)
def F (k s : ℕ) (x y : ℂ) := ∑' n : ℕ, x^(n+1) * W k s y n
def F₂ (a k s : ℕ) (x y : ℂ) := ∑' n : ℕ, x^(n+1) * W k s y (a*(n+1)-1)

variable {k s : ℕ} {x y : ℂ}

lemma term_bound (hy : ‖y‖ ≤ 1) (m n s : ℕ) :
    ‖y^m * (term s n : ℂ)‖ ≤ term s n := by
  have ht : 0 ≤ term s n := by unfold term; positivity
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht]
  exact mul_le_of_le_one_left ht (pow_le_one₀ (norm_nonneg _) hy)

lemma W_sum (hk : 0 < k) (hs : 2 ≤ s) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    HasSum (fun m => y^m * (term s (n+k*m) : ℂ)) (W k s y n) :=
  (Summable.of_norm_bounded (row_sum hk hs n).summable fun _ => term_bound hy _ _ _).hasSum

lemma F_sum (hk : 0 < k) (hs : 3 ≤ s) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    HasSum (fun n : ℕ => x^(n+1) * W k s y n) (F k s x y) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (plain hk hs).summable fun n => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
    ((W_sum hk (by omega : 2 ≤ s) hy n).norm_le_of_bounded
      (row_sum hk (by omega) n) fun _ => term_bound hy _ _ _)

lemma W_step (hk : 0 < k) (hs : 2 ≤ s) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    W k s y n = term s n + y * W k s y (n+k) := by
  unfold W
  rw [(W_sum hk hs hy n).summable.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, mul_zero, add_zero, one_mul, pow_succ', mul_add, mul_one, mul_assoc,
    add_comm, add_assoc, add_left_comm]

lemma W_lerch (hk : 0 < k) (s : ℕ) (y : ℂ) (j : ℕ) :
    W k s y j = lerch y s ((j+1 : ℝ)/k) / (k : ℂ)^s := by
  unfold W lerch
  rw [← tsum_div_const]
  refine tsum_congr fun m => ?_
  unfold term
  push_cast
  have hk₀ : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [div_div, ← mul_pow, add_mul, div_mul_cancel₀ _ hk₀]
  ring

private theorem difference (hk : 0 < k) (hs : 3 ≤ s) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (y - x^k) * F k s x y =
      y * (∑ j ∈ range k, x^(j+1) * W k s y j) - x^k * polylog s x := by
  have hf := F_sum hk hs hx hy
  have ht := (hasSum_nat_add_iff' k).mpr hf
  have hl : HasSum (fun n : ℕ => x^(n+1) * (term s n : ℂ)) (polylog s x) :=
    (Summable.of_norm_bounded (term_sum (by omega : 2 ≤ s)).summable
      (fun _ => term_bound hx _ _ _)).hasSum
  have he : x^k * F k s x y = x^k * polylog s x +
      y * (F k s x y - ∑ j ∈ range k, x^(j+1) * W k s y j) := by
    apply (hf.mul_left (x^k)).unique
    refine ((hl.mul_left (x^k)).add (ht.mul_left y)).congr_fun fun n => ?_
    rw [W_step hk (by omega) hy n, show n+k+1 = k+(n+1) by omega, pow_add x k]
    ring
  linear_combination -he

theorem proposition_1a_mul (hk : 0 < k) (hs : 3 ≤ s) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (y - x^k) * F k s x y =
      (∑ j ∈ range k, x^(j+1) * y / (k : ℂ)^s * lerch y s ((j+1 : ℝ)/k)) -
        x^k * polylog s x := by
  rw [difference hk hs hx hy, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [W_lerch hk]; ring

theorem proposition_1a (hk : 0 < k) (hs : 3 ≤ s) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hne : y ≠ x^k) :
    F k s x y = ((∑ j ∈ range k, x^(j+1) * y / (k : ℂ)^s *
      lerch y s ((j+1 : ℝ)/k)) - x^k * polylog s x) / (y - x^k) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm]
  exact proposition_1a_mul hk hs hx hy

theorem proposition_1a_one (hk : 0 < k) (hs : 3 ≤ s) (hx : ‖x‖ < 1) :
    F k s x 1 = (((-1 : ℂ)^s / ((k : ℂ)^s * (s-1).factorial)) *
      (∑ j ∈ range k, x^(j+1) * (polygamma (s-1) ((j+1 : ℝ)/k) : ℂ)) -
      x^k * polylog s x) / (1 - x^k) := by
  have hn : 1 ≠ x^k := by
    intro h
    have h' := pow_lt_one₀ (norm_nonneg x) hx hk.ne'
    rw [← norm_pow, ← h, norm_one] at h'
    exact lt_irrefl _ h'
  rw [eq_div_iff (sub_ne_zero.mpr hn), mul_comm, difference hk hs hx.le (by simp), one_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [psi_row hk (by omega)]
  have hw : W k s 1 j = (row k s j : ℂ) := by simp [W, row, Complex.ofReal_tsum]
  rw [hw]
  push_cast
  have he : (-1 : ℂ)^s * (-1)^s = 1 := by rw [← mul_pow]; norm_num
  have hf : ((s-1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  grind

private lemma roots_sum {a : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ a) (d : ℕ) :
    ∑ r ∈ range a, (ζ^d)^r = if a ∣ d then (a : ℂ) else 0 := by
  split_ifs with hd
  · simp [(hζ.pow_eq_one_iff_dvd d).mpr hd]
  · have h := geom_sum_mul (ζ^d) a
    rw [pow_right_comm ζ d a, hζ.pow_eq_one, one_pow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd d).mp hd))

private lemma embed_inj {a : ℕ} (ha : 0 < a) :
    Function.Injective (fun n : ℕ => a*(n+1)-1) := by
  intro m n h
  have hm : 0 < a*(m+1) := by positivity
  have hn : 0 < a*(n+1) := by positivity
  dsimp at h
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left ha (show a*(m+1) = a*(n+1) by omega))

theorem F₂_sum {a : ℕ} (ha : 0 < a) (hk : 0 < k) (hs : 3 ≤ s) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    HasSum (fun n : ℕ => x^(n+1) * W k s y (a*(n+1)-1)) (F₂ a k s x y) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded ((plain hk hs).summable.comp_injective (embed_inj ha)) fun n => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
    ((W_sum hk (by omega : 2 ≤ s) hy _).norm_le_of_bounded
      (row_sum hk (by omega) _) fun _ => term_bound hy _ _ _)

theorem root_filter {a : ℕ} (ha : 0 < a) (hk : 0 < k) (hs : 3 ≤ s)
    {ζ u : ℂ} (hζ : IsPrimitiveRoot ζ a) (hu : ‖u‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    F₂ a k s (u^a) y = (∑ r ∈ range a, F k s (ζ^r*u) y) / (a : ℂ) := by
  let f (r n : ℕ) := (ζ^r*u)^(n+1) * W k s y n
  let g (n : ℕ) := (∑ r ∈ range a, f r n) / (a : ℂ)
  have hf : ∀ r ∈ range a, Summable (f r) := fun r _ =>
    (F_sum hk hs (by simpa [norm_mul, norm_pow, hζ.norm'_eq_one ha.ne'] using hu :
      ‖ζ^r*u‖ ≤ 1) hy).summable
  have hg (n : ℕ) : g n = if a ∣ n+1 then u^(n+1) * W k s y n else 0 := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    simp only [g, f, mul_pow, pow_right_comm ζ _ (n+1), ← sum_mul, roots_sum hζ]
    split_ifs <;> simp [ha', mul_assoc]
  have hr : Function.support g ⊆ Set.range (fun n => a*(n+1)-1) := by
    intro n hn
    change g n ≠ 0 at hn
    rw [hg] at hn
    split_ifs at hn with h
    · obtain ⟨b, hb⟩ := h
      cases b with
      | zero => simp at hb
      | succ b => exact ⟨b, by dsimp; rw [← hb]; omega⟩
    · contradiction
  change _ = (∑ r ∈ range a, ∑' n, f r n) / _
  rw [← Summable.tsum_finsetSum hf, ← tsum_div_const, ← (embed_inj ha).tsum_eq hr]
  unfold F₂
  refine tsum_congr fun n => ?_
  rw [hg, Nat.sub_add_cancel (show 1 ≤ a*(n+1) by exact Nat.mul_pos ha (by omega)),
    ite_eq_left (dvd_mul_right _ _), pow_mul]

theorem proposition_1b {a : ℕ} (ha : 0 < a) (hk : 0 < k) (hs : 3 ≤ s)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    F₂ a k s x y = (∑ r ∈ range a,
      F k s (Complex.exp (2 * Real.pi * Complex.I / a)^r * x^((a : ℂ)⁻¹)) y) / (a : ℂ) := by
  have hu : ‖x^((a : ℂ)⁻¹)‖ ≤ 1 := by
    by_contra! h
    have ht := one_lt_pow₀ h ha.ne'
    rw [← norm_pow, Complex.cpow_nat_inv_pow x ha.ne'] at ht
    exact hx.not_gt ht
  simpa only [Complex.cpow_nat_inv_pow x ha.ne'] using
    root_filter ha hk hs (Complex.isPrimitiveRoot_exp a ha.ne') hu hy

end Gaps
