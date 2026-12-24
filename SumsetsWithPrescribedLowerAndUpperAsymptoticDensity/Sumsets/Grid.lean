import Sumsets.LemmaTwo

/-! A thin family of digit grids for the external sparse-set input to Lemma 3.
At scale q = 2^m each term contains one base-q digit and a short adjustment. -/
noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

def width (k : ℕ) := 2*k*2^k
def grid (k m : ℕ) : Finset ℕ :=
  ((range k) ×ˢ (range (width k * 2^m)) ×ˢ (range (k*m+1))).image
    (fun z => (2^m)^k + z.2.1 * (2^m)^z.1 + z.2.2)

def thin (k : ℕ) : Set ℕ := insert 0 {x | ∃ m, x ∈ grid k m}

theorem grid_mem {k m j d u : ℕ} (hj : j < k) (hd : d < width k * 2^m) (hu : u ≤ k*m) :
    (2^m)^k + d * (2^m)^j + u ∈ thin k :=
  Or.inr ⟨m,mem_image.mpr ⟨(j,d,u),by simp [hj,hd,hu],rfl⟩⟩

theorem grid_bound {k m x : ℕ} (hx : x ∈ grid k m) : (2^m)^k ≤ x := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  omega

theorem restrict_sum {S : Set ℕ} {n : ℕ} {T : Finset ℕ}
    (h : ∀ x ∈ S, x < n → x ∈ T) (j : ℕ) :
    ∀ x ∈ j • S, x < n → x ∈ j • T := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul,succ_nsmul]
    intro x hx hxn
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hx
    exact mem_add.mpr ⟨y,ih y hy (by omega),z,h z hz (by omega),rfl⟩

theorem grid_count {k m n : ℕ} (hm : 1 ≤ m) (hn : n < (2^(m+1))^k) :
    C ((k-1) • thin k) n ≤ ↑(((2*k*width k*(k+1)+1)*m^2*2^m)^(k-1) : ℕ) := by
  let U := (range (m+1)).biUnion (grid k)
  let T := insert 0 U
  have sub : ∀ x ∈ thin k, x < n → x ∈ T := by
    rintro x (rfl|⟨i,hi⟩) hx
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    refine mem_biUnion.mpr ⟨i,mem_range.mpr ?_,hi⟩
    by_contra! h
    exact (not_le_of_gt (hx.trans hn)) ((Nat.pow_le_pow_left (Nat.pow_le_pow_right
      (by decide : 0 < (2:ℕ)) h) k).trans (grid_bound hi))
  have b : T.card ≤ (2*k*width k*(k+1)+1)*m^2*2^m := by
    apply (card_insert_le _ _).trans
    rw [add_mul,one_mul,add_mul]
    apply Nat.add_le_add _ (show 1 ≤ m^2*2^m from show 0 < m^2*2^m by positivity)
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ range (m+1), k * (width k * 2^m * ((k+1)*m)) := by
        refine sum_le_sum fun i hi => ?_
        have h : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
        apply card_image_le.trans
        rw [card_product,card_product,card_range,card_range,card_range]
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
        rw [Nat.succ_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left k h) hm
      _ ≤ _ := by
        rw [sum_const,card_range,smul_eq_mul]
        apply (Nat.mul_le_mul_right _ (show m+1 ≤ 2*m by omega)).trans
        exact le_of_eq (by ring)
  rw [card_C]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card (t:=(k-1) • T) ?_) (card_nsmul_le.trans (Nat.pow_le_pow_left b _))
  intro x hx
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  exact restrict_sum sub _ x hy (mem_range.mp hx)

theorem thin_zero {k : ℕ} (hk : 1 ≤ k) {A : Set ℕ} (sub : A ⊆ thin k) :
    Density ((k-1) • A) 0 := by
  let c := (2*k*width k*(k+1)+1)
  have ht : Tendsto (fun m : ℕ => (c:ℝ)^(k-1)*(m^(2*(k-1)) / (2:ℝ)^m)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt (2*(k-1)) (by norm_num : (1:ℝ)<2)).const_mul
      ((c:ℝ)^(k-1))
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with n hn using hx.trans_le (unitD _ hn).1
  intro x hx
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually_lt_const hx)
  have hp : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
  filter_upwards [eventually_ge_atTop ((2^k)^(M+1))] with n hn
  obtain ⟨m,hl,hu⟩ := exists_nat_pow_near (le_trans (one_le_pow₀ hp.le) hn) hp
  have hm := (pow_lt_pow_iff_right₀ hp).mp (hn.trans_lt hu)
  rw [pow_right_comm] at hl hu
  refine lt_of_le_of_lt ((dmono (Set.nsmul_subset_nsmul_left sub) n).trans ?_) (hM m (by omega))
  rw [D]
  have h1 := grid_count (by omega : 1 ≤ m) hu
  have h2 : 0 < (((2^m)^k:ℕ):ℝ) := by positivity
  apply ((div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)).trans
    (div_le_div_of_nonneg_left ((bounds _ _).1.trans h1) h2 (Nat.cast_le.mpr hl))).trans
  unfold c
  push_cast
  rw [show ((2:ℝ)^m)^k = (2^m)^(k-1)*2^m by rw [← pow_succ,Nat.sub_add_cancel hk],
    mul_pow,mul_pow,pow_mul]
  apply le_of_eq; field_simp

end Sumsets
