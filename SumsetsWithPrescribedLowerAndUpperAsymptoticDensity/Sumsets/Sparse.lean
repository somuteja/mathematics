import Sumsets.Grid

/-! Proving the sparse-set input, using the rotation estimates from the
formalization of Additive Complements. -/
noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

open Complements (phase window phase_nonneg phase_lt_one phase_sub phase_between)

theorem adjust {θ δ : ℝ} (hi : Irrational θ) (hd : 0 < δ) :
    ∃ M : ℕ, ∀ x : ℕ, ∀ r : ℝ, δ ≤ r → r < 1 →
      ∃ u ≤ M, r-δ ≤ phase θ (x+u) ∧ phase θ (x+u) ≤ r := by
  obtain ⟨s,hp,hq⟩ := phase_between hi le_rfl (lt_min hd one_pos) (min_le_right _ _)
  let d := phase θ s
  refine ⟨s*⌊2/d⌋₊,?_⟩
  intro x r hr hr'
  let y := r+1-phase θ x
  have hy : 0 ≤ y := by unfold y; linarith [phase_lt_one θ x]
  have hy' : y ≤ 2 := by unfold y; linarith [phase_nonneg θ x]
  have dp : 0 < d := hp
  let j := ⌊y/d⌋₊
  refine ⟨s*j,Nat.mul_le_mul_left _ (Nat.floor_mono (div_le_div_of_nonneg_right hy' dp.le)),?_⟩
  have h1 : j*d ≤ y := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity))
  have h2 : y < (j+1:ℝ)*d := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one _)
  have h3 : d < δ := hq.trans_le (min_le_left _ _)
  let z := phase θ x + j*d - 1
  have hz : r-δ ≤ z ∧ z ≤ r := by unfold z; unfold y at *; constructor <;> linarith
  have he : phase θ (x+s*j) = z := by
    obtain ⟨t,ht⟩ := Int.fract_mul_natCast ((s:ℝ)*θ) j
    change d*j - Int.fract (s*θ*j) = (t:ℝ) at ht
    have h : d*j = Int.fract (s*θ*j) + t := by linarith
    change Int.fract (↑(x+s*j)*θ) = _
    push_cast
    rw [show ((x:ℝ)+s*j)*θ = x*θ+s*θ*j by ring, ← Int.fract_fract_add,← Int.fract_add_fract,
      ← Int.fract_add_intCast _ t,add_assoc,← h,mul_comm d]
    change Int.fract (phase θ x + j*d) = _
    rw [← Int.fract_sub_one]
    exact Int.fract_eq_self.mpr ⟨by change 0 ≤ z; linarith [hz.1],hz.2.trans_lt hr'⟩
  rwa [he]

/-- Choose the high digit first. Each chosen phase is just below r.
The last summand absorbs the unused adjustment and phase budget. -/
theorem represent {k m : ℕ} {θ t r δ : ℝ} (hk : 1 ≤ k) (hd : 0 < δ)
    (hr : δ ≤ r) (ht : r+k*δ < t)
    (adj : ∀ x : ℕ, ∃ u ≤ m, r-δ ≤ phase θ (x+u) ∧ phase θ (x+u) ≤ r)
    (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (y v : ℕ)
    (hy : y < width k * (2^m)^j) (hv : j*m ≤ v) (hv' : v ≤ k*m)
    (hp : j*r ≤ phase θ (j*(2^m)^k+y+v) ∧
      phase θ (j*(2^m)^k+y+v) ≤ j*r+(k-(j:ℝ))*δ) :
    j*(2^m)^k+y+v ∈ j • (thin k ∩ window θ t) := by
  induction j, hj using Nat.le_induction generalizing y v with
  | base =>
    rw [one_smul]
    refine ⟨?_,?_⟩
    · simpa using grid_mem (m:=m) (j:=0) (d:=y) hk (by simpa using hy) hv'
    · change phase θ _ < t
      norm_num at hp
      norm_num
      linarith [hp.2]
  | succ j hj ih =>
    let q := 2^m
    let d := y/q^j
    let w := y%q^j
    let x := q^k + d*q^j
    have hq : 0 < q^j := by unfold q; positivity
    have hd' : d < width k * 2^m := by
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      rw [pow_succ',← mul_assoc] at hy
      exact hy
    obtain ⟨u,hu,h1,h2⟩ := adj x
    let n := (j+1)*q^k+y+v
    have h3 : x+u ≤ n := by
      unfold n x d; rw [Nat.succ_mul]; rw [Nat.succ_mul] at hv
      have := Nat.div_mul_le_self y (q^j)
      omega
    have e : n-(x+u) = j*q^k+w+(v-u) := by
      have h := Nat.mod_add_div y (q^j)
      rw [mul_comm (q^j)] at h
      unfold n x d w
      rw [Nat.succ_mul]
      rw [Nat.succ_mul] at hv
      apply Nat.sub_eq_of_eq_add
      linarith only [h, Nat.sub_add_cancel (show u ≤ v by omega)]
    have jw : w < width k * (2^m)^j :=
      (Nat.mod_lt _ hq).trans_le (Nat.le_mul_of_pos_left _ (by unfold width; positivity))
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    change (↑(j+1):ℝ)*r ≤ phase θ n ∧ phase θ n ≤ ↑(j+1)*r+(k-(↑(j+1):ℝ))*δ at hp
    push_cast at hp
    have h4 : phase θ (x+u) ≤ phase θ n := by nlinarith [hp.1]
    have h5 := phase_sub h3 h4
    rw [e] at h5
    rw [Nat.succ_mul] at hv
    have h6 := ih (by omega) w (v-u) jw (by omega) (by omega) (by
      change j*r ≤ phase θ (j*q^k+w+(v-u)) ∧ phase θ (j*q^k+w+(v-u)) ≤ _
      rw [h5]; constructor <;> linarith [hp.1,hp.2])
    rw [succ_nsmul]
    refine Set.mem_add.mpr ⟨_,h6,x+u,⟨grid_mem (by omega : j < k) hd' (hu.trans
      (Nat.le_mul_of_pos_left m hk)),h2.trans_lt (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])⟩,?_⟩
    change j*q^k+w+(v-u)+(x+u) = n
    rw [← e,Nat.sub_add_cancel h3]

theorem sparse_lower {θ a b ε : ℝ} {k : ℕ} (hi : Irrational θ) (hk : 1 ≤ k)
    (ha : a ≤ 1) (hb : b < a) (he : 0 < ε) :
    ∀ᶠ n in atTop, ε ≤ phase θ n → phase θ n < b →
      n ∈ k • (thin k ∩ window θ (a/k)) := by
  have hp : (0:ℝ) < k := by positivity
  let δ := min (ε/k) ((a/k-b/k)/(2*k))
  have h : 0 < a/k-b/k := sub_pos.mpr (div_lt_div_of_pos_right hb hp)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M,H⟩ := adjust hi hd
  let L := fun m : ℕ => 2*k*(2^m)^k
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop_mono (f:=fun m : ℕ => 2^m) _ (tendsto_pow_atTop_atTop_of_one_lt (by decide))
    intro m
    exact (le_self_pow₀ (by exact Nat.one_le_pow _ _ (by decide)) (by omega : k ≠ 0)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  filter_upwards [eventually_ge_atTop (L M)] with n hn
  intro h1 h2
  obtain ⟨m,hm,hl,hu⟩ := locate hL hn
  let r := phase θ n/k
  have hr : δ ≤ r := (min_le_left _ _).trans (div_le_div_of_nonneg_right h1 hp.le)
  have hr' : r < 1 := (div_lt_one hp).mpr (by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk])
  have ht : r+k*δ < a/k := by
    have h3 := (le_div_iff₀ (by positivity : (0:ℝ)<2*k)).mp
      (show δ ≤ (a/k-b/k)/(2*k) from min_le_right _ _)
    unfold r
    linarith [div_lt_div_of_pos_right h2 hp]
  have hadj (x : ℕ) : ∃ u ≤ m, r-δ ≤ phase θ (x+u) ∧ phase θ (x+u) ≤ r := by
    obtain ⟨u,h,h'⟩ := H x r hr hr'
    exact ⟨u,h.trans hm,h'⟩
  let y := n-k*(2^m)^k-k*m
  have hy : y < width k*(2^m)^k := by
    have h3 : L (m+1) = width k*(2^m)^k := by
      unfold L width; rw [pow_succ,mul_pow]; ring
    rw [h3] at hu
    unfold y; omega
  have e : k*(2^m)^k+y+k*m = n := by
    have h3 : m ≤ (2^m)^k := (Nat.lt_two_pow_self (n:=m)).le.trans
      (le_self_pow₀ (by exact Nat.one_le_pow _ _ (by decide)) (by omega))
    have h4 := Nat.mul_le_mul_left k h3
    unfold L at hl
    rw [mul_assoc] at hl
    unfold y; omega
  have hp' : (k:ℝ)*r = phase θ n := mul_div_cancel₀ _ hp.ne'
  have hmem := represent hk hd hr ht hadj k hk le_rfl y (k*m) hy le_rfl le_rfl (by
    rw [e,hp']; simp)
  rwa [e] at hmem

theorem window_diff {θ b ε : ℝ} (hi : Irrational θ) (he : 0 < ε) (heb : ε < b)
    (hb : b ≤ 1) : Complements.HasDensity (window θ b \ window θ ε) (b-ε) := by
  have h := (Complements.density_window hi (he.trans heb).le hb).sub
    (Complements.density_window hi he.le (heb.le.trans hb))
  apply h.congr
  intro x
  rw [← sub_div]
  congr 1
  unfold Complements.count
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Set.mem_sdiff,window,Set.mem_ofPred_eq]
  by_cases h₁ : phase θ (i+1) < ε
  · simp [h₁,h₁.trans heb]
  · by_cases h₂ : phase θ (i+1) < b <;> simp [h₁,h₂]

/-- The external input of Lemma 3, proved here without an axiom. -/
theorem sparse {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ A : Set ℕ, 0 ∈ A ∧ Density ((k-1) • A) 0 ∧ Density (k • A) a := by
  let θ := Real.sqrt 2
  have hi : Irrational θ := irrational_sqrt_two
  let A := thin k ∩ window θ (a/k)
  refine ⟨A,⟨Set.mem_insert _ _,show phase θ 0 < a/k by simp [phase]; positivity⟩,thin_zero hk Set.inter_subset_left,of_old ?_⟩
  apply Complements.density_of_approx
  · intro x hx
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hx ha)
    obtain ⟨ε,he,he'⟩ := exists_between (lt_min (lt_of_le_of_lt (le_max_right _ _) hb)
      (sub_pos.mpr (lt_of_le_of_lt (le_max_left _ _) hb)))
    let T := window θ b \ window θ ε
    refine ⟨T ∩ k • A,Set.inter_subset_right,b-ε,?_,by linarith [lt_of_lt_of_le he' (min_le_right _ _)]⟩
    apply (window_diff hi he (he'.trans_le (min_le_left _ _)) (hb'.le.trans ha'.le)).congr
    filter_upwards [sparse_lower hi hk ha'.le hb' he] with n hn
    exact ⟨fun h => ⟨h,hn (le_of_not_gt h.2) h.1⟩,fun h => h.1⟩
  · intro x hx
    refine ⟨window θ a,?_,a,Complements.density_window hi ha.le ha'.le,hx⟩
    have h := Complements.sumset_upper θ (a/k) hk
    rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)] at h
    exact (Set.nsmul_subset_nsmul_left Set.inter_subset_right).trans h

end Sumsets
