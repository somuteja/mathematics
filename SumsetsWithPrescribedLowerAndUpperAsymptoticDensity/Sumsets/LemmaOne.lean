import Sumsets.Sums

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

theorem mem_block {α β : ℝ} (hp : 0 < α) (hb : 0 < β) {x i : ℕ} :
    (α^i ≤ (x:ℝ) ∧ (x:ℝ) ≤ β*α^i) ↔ left α i ≤ x ∧ x < right α β i := by
  simp only [left,right,Nat.ceil_le,Nat.lt_succ_iff,Nat.le_floor_iff (show 0 ≤ β*α^i by positivity)]

theorem gap {α β : ℝ} (ha : 1 < α) (hb : 0 < β) {i x : ℕ}
    (l : right α β i ≤ x) (r : x < left α (i+1)) (p q m : ℕ) : x ∉ blocks α β p q m := by
  rintro ⟨⟨j,_,hj,hj'⟩,_⟩
  by_cases h : j ≤ i
  · have he : (x:ℝ) ≤ β*α^i := hj'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ha.le h) hb.le)
    exact (not_lt_of_ge l) (Nat.lt_succ_of_le (Nat.le_floor he))
  exact (not_lt_of_ge (le_trans (pow_le_pow_right₀ ha.le (by omega : i+1 ≤ j)) hj))
    (Nat.lt_ceil.mp r)

theorem left_top {α : ℝ} (ha : 1 < α) : Tendsto (left α) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt ha)

theorem formula {α β E : ℝ} {p q : ℕ} {S : Set ℕ} (hq : 0 < q)
    (hb : 1 < β) (ha : β < α) (f : Flow S (left α) (right α β) ((p:ℝ)/q) E) :
    Pair S ((β-1)*p/((α-1)*q)) (α*(β-1)*p/((α-1)*β*q)) := by
  have h1 : 0 < α-1 := by linarith
  have h2 : 0 < β := by linarith
  have h3 : 0 < β-1 := by linarith
  apply geometric hb ha f
  · exact div_nonneg (mul_nonneg h3.le (by positivity)) (by positivity)
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (mul_nonneg h3.le (Nat.cast_nonneg (α:=ℝ) p))]
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (Nat.cast_nonneg (α:=ℝ) p)]
  · field_simp
  · field_simp; ring

theorem example_2 {α β : ℝ} {p q : ℕ} (hb : 1 < β) (ha : β < α)
    (hp : p ≤ q) (hq : 0 < q) :
    Pair (blocks α β p q 1) ((β-1)*p/((α-1)*q)) (α*(β-1)*p/((α-1)*β*q)) := by
  have hap := hb.trans ha
  have hbp : 0 < β := by linarith
  apply formula hq hb ha
  apply flow_of (M:=0) hp hq (left_top hap)
  filter_upwards [eventually_ge_atTop 1] with i hi
  obtain ⟨l,r⟩ := endpoints hb ha i
  exact ⟨l,r,fun x hx hy => ⟨fun h => h.2,fun h =>
    ⟨⟨i,hi,(mem_block (by linarith : 0 < α) hbp).mpr ⟨hx,hy⟩⟩,h⟩⟩,
    fun _ hx hy => gap hap hbp hx hy _ _ _⟩

theorem example_1 {α β : ℝ} (hb : 1 < β) (ha : β < α) :
    Pair {x : ℕ | ∃ i ≥ 1, α^i ≤ (x:ℝ) ∧ (x:ℝ) ≤ β*α^i}
      ((β-1)/(α-1)) (α*(β-1)/((α-1)*β)) := by
  simpa [blocks,Nat.mod_one] using example_2 hb ha (le_refl 1) (by decide)

theorem full_periods {α β : ℝ} {p q : ℕ} (ha : 1 < α) (hb : 2 < β) (hp : p < q) :
    ∀ᶠ i in atTop, ∃ l r : ℕ, 2*l ≤ r ∧ left α i ≤ q*l ∧ q*l ≤ left α i + q ∧
      right α β i ≤ q*r + 2*q ∧ box q l r p ⊆ blocks α β (p+1) q 0 := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop (sub_pos.mpr hb)
  have hq : 0 < q := by omega
  have hap : 0 < α := by linarith
  have hbp : 0 < β := by linarith
  filter_upwards [ht.eventually (eventually_ge_atTop (5*(q:ℝ)+2))] with i hi
  let L := left α i
  let R := right α β i
  have h : 2*L + 5*q ≤ R := by
    have hl : (L:ℝ) < α^i+1 := Nat.ceil_lt_add_one (by positivity)
    have hr : β*α^i < (R:ℝ) := by unfold R right; rw [Nat.cast_succ]; exact Nat.lt_floor_add_one _
    exact_mod_cast (show 2*(L:ℝ)+5*q ≤ R by linarith)
  let l := L/q+1
  let r := R/q-1
  have ll : L ≤ q*l ∧ q*l ≤ L+q := by
    unfold l; rw [Nat.mul_succ]; have := Nat.mod_add_div L q; have := Nat.mod_lt L hq; constructor <;> omega
  have hr : q ≤ R := by omega
  have rr : q*r+q ≤ R ∧ R ≤ q*r+2*q := by
    unfold r; rw [Nat.mul_sub, mul_one]
    have h1 := Nat.mod_add_div R q
    have h2 := Nat.mod_lt R hq
    have h3 := Nat.le_mul_of_pos_right q ((Nat.le_div_iff_mul_le hq).mpr (by simpa using hr : 1*q ≤ R))
    omega
  have hlr : 2*l ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [mul_left_comm]; omega
  refine ⟨l,r,hlr,ll.1,ll.2,rr.2,?_⟩
  rintro _ ⟨y,z,hy,hy',hz,rfl⟩
  refine ⟨⟨i,Nat.zero_le _,(mem_block hap hbp).mpr ?_⟩,?_⟩
  · change L ≤ _ ∧ _ < R
    have := Nat.mul_le_mul_left q hy
    have := Nat.mul_le_mul_left q hy'
    omega
  · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : z < q)]
    omega

theorem lemma_1 {α β : ℝ} {p q k : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hpq : k*(p-1)+1 ≤ q) (hb : 2 < β) (ha : k*β < α) :
    Pair (k • blocks α β p q 0)
      ((k*β-1)*(↑(k*(p-1)+1):ℝ)/((α-1)*q))
      (α*(k*β-1)*(↑(k*(p-1)+1):ℝ)/((α-1)*(k*β)*q)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  simp only [Nat.succ_sub_one] at *
  have hkt := Nat.le_mul_of_pos_left t (by omega : 0 < k)
  have hq : 0 < q := by omega
  have hb' : 1 < k*β := by nlinarith [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have ha' := hb'.trans ha
  have H := full_periods ha' hb (by omega : t < q)
  obtain ⟨i₀,s,r₀,hs,_,_,_,hs'⟩ := H.exists
  have anchor : box q s s t ⊆ blocks α β (t+1) q 0 := by
    rintro x ⟨y,z,u,v,w,e⟩
    exact hs' ⟨y,z,u,by omega,w,e⟩
  let M := 2*q + q*((k-1)*s) + 2*k*q + k
  apply formula hq hb' ha
  apply flow_of (M:=M) hpq hq (left_top ha')
  filter_upwards [H,(left_top ha').eventually (eventually_ge_atTop (q*s))] with i hi hsi
  obtain ⟨l,r,hlr,hl,hl',hr,sub⟩ := hi
  obtain ⟨h1,h2⟩ := endpoints hb' ha i
  refine ⟨h1,h2,?_,?_⟩
  · intro x hx hy
    refine ⟨fun h => (outer ha' (by linarith : 0 < β) t q k (by omega) h).2,fun h => ?_⟩
    apply cover hlr (Nat.le_of_mul_le_mul_left (hsi.trans hl) hq) anchor sub (by omega : 1 ≤ k)
    have e := Nat.mod_add_div x q
    have hmod := Nat.mod_lt x hq
    have hr' : right α (k*β) i ≤ k * right α β i := by
      have h : β*α^i < (right α β i : ℝ) := by
        unfold right; rw [Nat.cast_succ]; exact Nat.lt_floor_add_one _
      have h' := mul_lt_mul_of_pos_left h (show (0:ℝ) < k by positivity)
      rw [← mul_assoc,← Nat.cast_mul] at h'
      have hα : 0 < α := by linarith
      have hβ : 0 < β := by linarith
      exact (Nat.floor_lt (by positivity)).mpr h'
    refine ⟨x/q,x%q,?_,?_,by omega,by omega⟩
    · apply Nat.le_of_mul_le_mul_left _ hq
      rw [mul_add]
      unfold M at hx
      omega
    · apply Nat.le_of_mul_le_mul_left _ hq
      have hkr := Nat.mul_le_mul_left k hr
      rw [mul_add,mul_left_comm k q,← mul_assoc k 2,mul_comm k 2] at hkr
      unfold M at hy
      omega
  · intro x hx hy h
    exact gap ha' (by linarith : 0 < (k:ℝ)*β) (by omega : right α (k*β) i ≤ x)
      (by omega : x < left α (i+1)) _ _ _ (outer ha' (by linarith : 0 < β) t q k (by omega) h)

end Sumsets
