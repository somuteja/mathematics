import Sumsets.Sums

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

def Q (n : ℕ) : ℕ := 2^(n^2)
def broad : Set ℕ := {x | ∃ n ≥ 1, Q n ≤ x ∧ x ≤ n*Q n}

theorem Qmono : StrictMono Q := by
  intro i j h
  exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by nlinarith : i^2 < j^2)

theorem Qpos (n : ℕ) : 0 < Q n := by unfold Q; positivity

theorem Qstep (n : ℕ) : Q (n+1) = Q n * 2^n * 2^(n+1) := by
  unfold Q; rw [← pow_add,← pow_add]; congr 1; ring

theorem before {A : Set ℕ} {y n : ℕ} (h : ∀ x ∈ A, x < n → x ≤ y)
    (k : ℕ) : ∀ x ∈ k • A, x < n → x ≤ k*y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,Nat.succ_mul]
    intro x hx hxn
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hx
    exact Nat.add_le_add (ih u hu (by omega)) (h v hv (by omega))

theorem enclosed {A : Set ℕ} {y n : ℕ} (h : ∀ x ∈ A, x < n → x < y) :
    C A n ≤ y := by
  rw [card_C]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card (t:=range y) ?_) (card_range _).le
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  exact mem_range.mpr (h _ h2 (mem_range.mp h1))

theorem filled {A : Set ℕ} {l r : ℕ} (h : Set.Icc l r ⊆ A) :
    (r:ℝ)-l ≤ C A r := by
  have he : Ico l r ⊆ (range r).filter (· ∈ A) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_Ico.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr v,h ⟨u,v.le⟩⟩
  rw [card_C,sub_le_iff_le_add]
  have hc := card_le_card he
  rw [Nat.card_Ico] at hc
  exact_mod_cast (Nat.sub_le_iff_le_add.mp hc)

theorem lemma_2 {k : ℕ} (hk : 1 ≤ k) : Pair (k • broad) 0 1 := by
  apply pair_of
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with n hn using hx.trans_le (unitD _ hn).1
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with n hn using (unitD _ hn).2.trans_lt hx
  · intro x hx N
    have ht : Tendsto (fun n : ℕ => ((k:ℝ)+1)/2^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (ht.eventually_lt_const hx)).exists
    refine ⟨Q (n+1),hn.trans ((Nat.le_succ n).trans (Qmono.id_le _)),?_⟩
    have h : ∀ y ∈ broad, y < Q (n+1) → y ≤ n*Q n := by
      rintro y ⟨i,_,l,u⟩ hy
      have hi : i ≤ n := Nat.le_of_lt_succ (Qmono.lt_iff_lt.mp (l.trans_lt hy))
      exact u.trans (Nat.mul_le_mul hi (Qmono.monotone hi))
    have c := enclosed (A:=k • broad) (n:=Q (n+1)) (y:=k*(n*Q n)+1)
      (fun y hy hl => Nat.lt_succ_of_le (before h k y hy hl))
    have hp := Qpos n
    have hq := Qpos (n+1)
    apply lt_of_le_of_lt _ he
    rw [D,div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (k*(n*Q n)+1)*2^n ≤ (k+1)*Q (n+1) := by
      rw [Qstep]
      have h₁ : n ≤ 2^(n+1) := by have := Nat.lt_two_pow_self (n:=n+1); omega
      have h₂ : 1 ≤ Q n * 2^(n+1) := show 0 < Q n * 2^(n+1) by positivity
      nlinarith only [Nat.mul_le_mul_left (k*Q n*2^n) h₁,Nat.mul_le_mul_right (2^n) h₂]
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (by exact_mod_cast h1)
  · intro x hx N
    obtain ⟨n,hn,hp,he⟩ := ((eventually_ge_atTop N).and ((eventually_ge_atTop 1).and
      ((small 1).eventually_lt_const (sub_pos.mpr hx)))).exists
    have hq := Qpos n
    have hr : Q n ≤ n*Q n := Nat.le_mul_of_pos_left _ hp
    have h := interval_power (k:=k) (A:=broad) hr (fun y hy => ⟨n,hp,hy⟩)
    refine ⟨k*(n*Q n),hn.trans ((Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_left _ hk)),?_⟩
    apply (lt_div_iff₀ (by positivity : (0:ℝ) < ↑(k*(n*Q n)))).mpr
    apply lt_of_lt_of_le _ (filled h)
    push_cast
    have h' := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp he
    linarith only [mul_lt_mul_of_pos_left h' (by positivity : 0 < (k:ℝ)*Q n)]

end Sumsets
