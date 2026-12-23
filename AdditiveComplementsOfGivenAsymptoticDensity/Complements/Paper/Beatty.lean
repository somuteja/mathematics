module

public import Complements.Intervals

/-! Section 4, Case B. Use the restricted Beatty sequence with θ = 1/α.
On each of j equal subintervals one fixed index supplies j−1 summands. -/
@[expose] public section
noncomputable section
open Filter
open scoped Classical Pointwise
namespace Complements.Paper

def term (θ : ℝ) (n : ℕ) : ℕ := ⌊θ * n⌋₊

def strip (θ a b : ℝ) : Set ℕ := term θ '' visits θ (Set.Ico a b)

def beatty (θ t : ℝ) : Set ℕ := strip θ 0 t

theorem strip_density {θ a b : ℝ} (hi : Irrational θ) (hp : 1 < θ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    HasDensity (strip θ a b) ((b-a)/θ) :=
  corollary_2_2 hi hp ha hab hb Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self

theorem decompose {θ : ℝ} (hp : 0 < θ) (n : ℕ) :
    θ * n = (term θ n : ℝ) + phase θ n := by
  have h := Int.floor_add_fract (θ * n)
  rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ θ * n), Int.cast_natCast] at h
  unfold term phase
  rw [mul_comm (n : ℝ) θ]
  exact h.symm

theorem split_unique {θ r : ℝ} {n x : ℕ} (e : θ * n = (x : ℝ) + r)
    (hl : 0 ≤ r) (hu : r < 1) : term θ n = x ∧ phase θ n = r := by
  constructor
  · exact (Nat.floor_eq_iff (show 0 ≤ θ * n by rw [e]; positivity)).mpr
      ⟨by linarith, by linarith⟩
  · unfold phase
    rw [mul_comm, e, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨hl, hu⟩]

/-- No carry occurs in the sum of the fractional parts. This is (8). -/
theorem beatty_upper {θ t : ℝ} (hp : 0 < θ) (ht : 0 ≤ t)
    {j : ℕ} (hj : 1 ≤ j) (hjt : j*t ≤ 1) :
    j • beatty θ t ⊆ strip θ 0 (j*t) := by
  induction j, hj using Nat.le_induction with
  | base => simp [beatty]
  | succ j hj ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hjt
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨n, ⟨hn, hn₀, hn₁⟩, rfl⟩ := ih (by linarith) ha
    obtain ⟨m, ⟨hm, hm₀, hm₁⟩, rfl⟩ := hb
    have e : θ * ↑(n+m) = (↑(term θ n + term θ m) : ℝ) + (phase θ n + phase θ m) := by
      push_cast
      rw [mul_add, decompose hp n, decompose hp m]
      ring
    have hh := add_lt_add hn₁ hm₁
    obtain ⟨he, hr⟩ := split_unique e (add_nonneg hn₀ hm₀) (hh.trans_le hjt)
    exact ⟨n+m, ⟨by omega, phase_nonneg _ _, hr.trans_lt hh⟩, he⟩

/-- Divide [a,a+jw) into j half-open intervals of width w. -/
private theorem cell {x a w : ℝ} (hl : a ≤ x) {j : ℕ} (hu : x < a + j*w) :
    ∃ i : Fin j, a + (i.val : ℝ)*w ≤ x ∧ x < a + (i.val : ℝ)*w + w := by
  induction j with
  | zero => simp at hu; linarith
  | succ j ih =>
    rw [Nat.cast_succ] at hu
    by_cases he : x < a + (j : ℝ)*w
    · obtain ⟨i, hi, hi'⟩ := ih he
      exact ⟨i.castSucc, hi, hi'⟩
    · exact ⟨⟨j, by omega⟩, le_of_not_gt he, show x < a + (j : ℝ)*w + w by linarith⟩

/-- Inequality (11). The chosen m works for the entire cell [l,l+w). -/
theorem cell_index {θ t l w : ℝ} (hi : Irrational θ) (ht : 0 < t) (ht' : t ≤ 1)
    {p : ℕ} (hp : 0 < p) (hl : 0 < l) (hw : w < t)
    (hu : l+w < (p : ℝ)*t + t) :
    ∃ m : ℕ, 0 < m ∧ phase θ m < t ∧
      l+w-t < (p : ℝ)*phase θ m ∧ (p : ℝ)*phase θ m < l := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h : max 0 ((l+w-t)/p) < min t (l/p) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨ht, div_pos hl hp'⟩, (div_lt_iff₀' hp').mpr (by linarith),
      (div_lt_div_iff_of_pos_right hp').mpr (by linarith)⟩
  obtain ⟨m, h₁, h₂⟩ := phase_between hi (le_max_left _ _) h ((min_le_left _ _).trans ht')
  obtain ⟨hpos, hm⟩ := max_lt_iff.mp h₁
  obtain ⟨hmt, hml⟩ := lt_min_iff.mp h₂
  refine ⟨m, ?_, hmt, (div_lt_iff₀' hp').mp hm, (lt_div_iff₀' hp').mp hml⟩
  by_contra! he
  simp [phase, Nat.eq_zero_of_le_zero he] at hpos

/-- Equations (13)–(16). Subtract p copies of the chosen index, then
identify both the integer and fractional parts of the remainder. -/
theorem beatty_remainder {θ t : ℝ} (hp : 0 < θ) (ht : t ≤ 1)
    {N p m : ℕ} (hm : 0 < m) (hmt : phase θ m < t) (hN : p*m < N)
    (hl : 0 < phase θ N - p*phase θ m) (hu : phase θ N - p*phase θ m < t) :
    term θ N ∈ (p+1) • beatty θ t := by
  have hfloor : p * term θ m ≤ term θ N := by
    unfold term
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ (p : ℝ) * (θ * m) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
      _ = θ * ↑(p*m) := by push_cast; ring
      _ ≤ θ * N := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN.le) hp.le
  have e : θ * ↑(N-p*m) = (↑(term θ N - p * term θ m) : ℝ) +
      (phase θ N - p*phase θ m) := by
    rw [Nat.cast_sub hN.le, Nat.cast_sub hfloor, Nat.cast_mul, Nat.cast_mul]
    linarith [decompose hp N, congrArg (fun x : ℝ => p * x) (decompose hp m)]
  obtain ⟨he, hr⟩ := split_unique e hl.le (hu.trans_le ht)
  have ha : term θ m ∈ beatty θ t := ⟨m, ⟨hm, phase_nonneg _ _, hmt⟩, rfl⟩
  have hb : term θ (N-p*m) ∈ beatty θ t :=
    ⟨N-p*m, ⟨by omega, phase_nonneg _ _, hr.trans_lt hu⟩, rfl⟩
  rw [succ_nsmul]
  exact Set.mem_add.mpr ⟨_, Set.nsmul_mem_nsmul (n := p) ha, _, hb,
    by rw [nsmul_eq_mul, Nat.cast_id, he, Nat.add_sub_of_le hfloor]⟩

/-- The trimmed strip in (10) lies in the sumset apart from a finite
initial segment. Here δ is half of the paper's ε. -/
theorem beatty_lower {θ t δ : ℝ} (hi : Irrational θ) (hp : 1 < θ)
    (ht : 0 < t) (ht' : t ≤ 1) {p : ℕ} (hpos : 0 < p)
    (hd : 0 < δ) (hd' : 2*δ < (p+1 : ℝ)*t) :
    ∃ L : ℕ, strip θ δ ((p+1 : ℝ)*t - δ) ∩ Set.Ici L ⊆ (p+1) • beatty θ t := by
  let w := ((p+1 : ℝ)*t - 2*δ) / (p+1 : ℝ)
  have hw : 0 < w := div_pos (by linarith) (by positivity)
  have he : (p+1 : ℝ)*w = (p+1 : ℝ)*t - 2*δ := mul_div_cancel₀ _ (by positivity)
  have hw' : w < t := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ p+1)
    linarith
  have hex (i : Fin (p+1)) : ∃ m : ℕ, 0 < m ∧ phase θ m < t ∧
      δ + (i.val : ℝ)*w + w - t < (p : ℝ)*phase θ m ∧
      (p : ℝ)*phase θ m < δ + (i.val : ℝ)*w := by
    have hle : (i.val : ℝ) ≤ p := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact cell_index hi ht ht' hpos (by positivity) hw'
      (by linarith [mul_le_mul_of_nonneg_right hle hw.le])
  let m := fun i => Classical.choose (hex i)
  have hm (i) := Classical.choose_spec (hex i)
  obtain ⟨M, hM⟩ := (Set.finite_range (fun i => term θ (p*m i))).bddAbove
  refine ⟨M+1, ?_⟩
  rintro _ ⟨⟨N, ⟨_, hl, hu⟩, rfl⟩, hx⟩
  change M+1 ≤ term θ N at hx
  obtain ⟨i, hil, hiu⟩ := cell (w := w) hl (j := p+1) (by rw [Nat.cast_succ]; linarith)
  have hN : p * m i < N := by
    apply (floor_strictMono hp.le).lt_iff_lt.mp
    exact lt_of_le_of_lt (hM (Set.mem_range_self i)) hx
  obtain ⟨hm₁, hm₂, hm₃, hm₄⟩ := hm i
  exact beatty_remainder (by linarith : 0 < θ) ht' hm₁ hm₂ hN
    (by linarith) (by linarith)

/-- Combine (8) and (9), using Corollary 2.2 to count both strips. -/
theorem density_beatty {θ t : ℝ} (hi : Irrational θ) (hp : 1 < θ)
    (ht : 0 < t) (ht' : t ≤ 1) {j : ℕ} (hj : 1 ≤ j) (hjt : j*t ≤ 1) :
    HasDensity (j • beatty θ t) (j*t/θ) := by
  have hp' : 0 < θ := by linarith
  have hub : HasDensity (strip θ 0 (j*t)) (j*t/θ) := by
    simpa using strip_density hi hp le_rfl (show 0 ≤ (j : ℝ)*t by positivity) hjt
  apply density_of_approx
  · intro a ha
    by_cases h : a < 0
    · exact ⟨∅, Set.empty_subset _, 0, density_empty, h⟩
    cases j with
    | zero => omega
    | succ p =>
      by_cases hzero : p = 0
      · subst p
        simp only [Nat.zero_add, one_smul, Nat.cast_one, one_mul] at hub ha ⊢
        exact ⟨_, Set.Subset.rfl, _, hub, ha⟩
      rw [Nat.cast_succ] at ha hjt
      have hlt := (lt_div_iff₀ hp').mp ha
      let δ := ((p+1 : ℝ)*t - a*θ) / 4
      have hd : 0 < δ := by unfold δ; linarith
      have hd' : 2*δ < (p+1 : ℝ)*t := by
        unfold δ
        linarith [mul_nonneg (le_of_not_gt h) hp'.le]
      obtain ⟨L, hL⟩ := beatty_lower hi hp ht ht' (by omega : 0 < p) hd hd'
      refine ⟨_, hL, (((p+1 : ℝ)*t - δ) - δ)/θ, ?_, ?_⟩
      · apply (strip_density hi hp hd.le (show δ ≤ (p+1 : ℝ)*t - δ by linarith)
          (by linarith)).congr
        filter_upwards [eventually_ge_atTop L] with n hn
        exact ⟨fun hx => ⟨hx, hn⟩, fun hx => hx.1⟩
      · apply (lt_div_iff₀ hp').mpr
        unfold δ
        linarith
  · intro b hb
    exact ⟨_, beatty_upper hp' ht.le hj hjt, _, hub, hb⟩

/-- The precise set used in Case B, with positive indices only. -/
theorem irrational_case {α : ℝ} (hi : Irrational α) (h₀ : 0 < α) (h₁ : α < 1)
    {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    HasDensity (j • beatty (1/α) (1/k)) (j*α/k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk₀ : (0 : ℝ) < k := by linarith
  rw [one_div]
  have h : (j : ℝ)*(1/k) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_one hk₀]
    exact_mod_cast hjk
  convert density_beatty hi.inv ((one_lt_inv₀ h₀).mpr h₁) (by positivity : (0 : ℝ) < 1/k)
    ((div_le_one hk₀).mpr hk') hj h using 1
  rw [div_inv_eq_mul]
  ring

end Complements.Paper
