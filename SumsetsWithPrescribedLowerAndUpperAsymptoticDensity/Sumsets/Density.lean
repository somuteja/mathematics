import Complements.Paper

/-! Counts on half-open intervals, and the inclusive densities used in the paper. -/
noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

def C (S : Set ℕ) (n : ℕ) : ℝ := ∑ i ∈ range n, if i ∈ S then 1 else 0
def D (S : Set ℕ) (n : ℕ) : ℝ := C S n / n
def ratio (S : Set ℕ) (n : ℕ) : ℝ := C S (n+1) / n
def lowerDensity (S : Set ℕ) := liminf (ratio S) atTop
def upperDensity (S : Set ℕ) := limsup (ratio S) atTop
def Pair (S : Set ℕ) (a b : ℝ) := lowerDensity S = a ∧ upperDensity S = b
def Density (S : Set ℕ) (a : ℝ) := Tendsto (D S) atTop (𝓝 a)

variable {S T : Set ℕ} {a b : ℝ}

theorem card_C (S : Set ℕ) (n : ℕ) :
    C S n = ↑((range n).filter (· ∈ S)).card := by simp [C, sum_boole]

theorem inclusive (S : Set ℕ) (n : ℕ) :
    ratio S n = ↑((Icc 0 n).filter (· ∈ S)).card / (n : ℝ) := by
  rw [ratio, card_C, Nat.range_succ_eq_Icc_zero]

theorem step (S : Set ℕ) {n m : ℕ} (h : n ≤ m) :
    C S n ≤ C S m ∧ C S m ≤ C S n + m - n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [show C S (m+1) = C S m + if m ∈ S then 1 else 0 from sum_range_succ _ _,
      Nat.cast_succ]
    split <;> constructor <;> linarith [ih.1, ih.2]

theorem bounds (S : Set ℕ) (n : ℕ) : 0 ≤ C S n ∧ C S n ≤ n := by
  simpa [show C S 0 = 0 by simp [C]] using step S (Nat.zero_le n)

theorem segment {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ x, m ≤ x → x < n → x ∈ S → x ∈ T) :
    C S n - C S m ≤ C T n - C T m := by
  unfold C
  rw [← sum_Ico_eq_sub _ hmn, ← sum_Ico_eq_sub _ hmn]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨l,u⟩ := mem_Ico.mp hx
  by_cases hx : x ∈ S
  · simp [hx, h x l u hx]
  · simp [hx]; split <;> norm_num

theorem local_le {n : ℕ} (h : ∀ x, x < n → x ∈ S → x ∈ T) : C S n ≤ C T n := by
  simpa [show ∀ U, C U 0 = 0 by simp [C]] using
    segment (S := S) (T := T) (Nat.zero_le n) (fun x _ => h x)

theorem dmono (h : S ⊆ T) (n : ℕ) : D S n ≤ D T n :=
  div_le_div_of_nonneg_right (local_le fun _ _ => @h _) (Nat.cast_nonneg _)

theorem unitD (S : Set ℕ) {n : ℕ} (hn : 0 < n) : 0 ≤ D S n ∧ D S n ≤ 1 :=
  ⟨div_nonneg (bounds S n).1 (by positivity), (div_le_one (by positivity)).mpr (bounds S n).2⟩

theorem small (c : ℝ) : Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem approx {f g e : ℕ → ℝ} {a : ℝ} (hg : Tendsto g atTop (𝓝 a))
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |f n - g n| ≤ e n) :
    Tendsto f atTop (𝓝 a) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hg.sub he) (by simpa only [add_zero] using hg.add he)
  · filter_upwards [h] with n hn
    linarith [(abs_le.mp hn).1]
  · filter_upwards [h] with n hn
    linarith [(abs_le.mp hn).2]

theorem of_old (h : Complements.HasDensity S a) : Density S a := by
  have ht : Tendsto (fun n : ℕ => Complements.count S n / (n : ℝ)) atTop (𝓝 a) := by
    simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
  apply approx ht (small 1)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [D, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < n from Nat.cast_pos.mpr hn)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e : C S (n+1) = (if 0 ∈ S then 1 else 0) + Complements.count S n := by
    unfold C Complements.count; rw [sum_range_succ', add_comm]
  have hs := step S (Nat.le_succ n)
  rw [Nat.cast_succ, e] at hs
  split at hs <;> rw [abs_le] <;> constructor <;> linarith [hs.1, hs.2]

theorem pair_of
    (lo : ∀ x < a, ∀ᶠ n in atTop, x < D S n)
    (hi : ∀ x > b, ∀ᶠ n in atTop, D S n < x)
    (low : ∀ x > a, ∀ N, ∃ n ≥ N, D S n < x)
    (high : ∀ x < b, ∀ N, ∃ n ≥ N, x < D S n) : Pair S a b := by
  have h : ∀ᶠ n in atTop, D S n ≤ ratio S n ∧ ratio S n ≤ D S n + 1 / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs := step S (Nat.le_succ n)
    rw [Nat.cast_succ] at hs
    unfold ratio D
    rw [← add_div]
    exact ⟨div_le_div_of_nonneg_right hs.1 (by positivity),
      div_le_div_of_nonneg_right (by linarith [hs.2]) (by positivity)⟩
  have l : ∀ x < a, ∀ᶠ n in atTop, x < ratio S n := by
    intro x hx
    filter_upwards [lo x hx,h] with n hn he using hn.trans_le he.1
  have u : ∀ x > b, ∀ᶠ n in atTop, ratio S n < x := by
    intro x hx
    obtain ⟨y, hy, hy'⟩ := exists_between hx
    filter_upwards [hi y hy,h,(small 1).eventually_lt_const (sub_pos.mpr hy')] with n hn he ht
    linarith [he.2]
  have L := isBoundedUnder_of_eventually_ge ((l (a-1) (by linarith)).mono fun _ h => h.le)
  have U := isBoundedUnder_of_eventually_le ((u (b+1) (by linarith)).mono fun _ h => h.le)
  refine ⟨le_antisymm ((liminf_le_iff U.isCoboundedUnder_ge L).mpr ?_)
      ((le_liminf_iff U.isCoboundedUnder_ge L).mpr l),
    le_antisymm ((limsup_le_iff L.isCoboundedUnder_le U).mpr u)
      ((le_limsup_iff L.isCoboundedUnder_le U).mpr ?_)⟩
  · intro x hx
    obtain ⟨y, hy, hy'⟩ := exists_between hx
    apply frequently_atTop.mpr
    intro N
    obtain ⟨M,hM⟩ := eventually_atTop.mp
      ((h.and ((small 1).eventually_lt_const (sub_pos.mpr hy'))).and (eventually_ge_atTop N))
    obtain ⟨n,hn,he⟩ := low y hy M
    obtain ⟨⟨hu,ht⟩,hl⟩ := hM n hn
    exact ⟨n,hl,by linarith [hu.2]⟩
  · intro x hx
    apply frequently_atTop.mpr
    intro N
    obtain ⟨M,hM⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop N))
    obtain ⟨n,hn,he⟩ := high x hx M
    exact ⟨n,(hM n hn).2,he.trans_le (hM n hn).1.1⟩

theorem Density.pair (h : Density S a) : Pair S a a := by
  obtain ⟨l,u⟩ := tendsto_order.mp h
  exact pair_of l u (fun x hx => frequently_atTop.mp (u x hx).frequently)
    (fun x hx => frequently_atTop.mp (l x hx).frequently)

end Sumsets
