import Sumsets.Sparse

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

variable {A B : Set ℕ} {a : ℝ} {k : ℕ}

theorem sum_local {n : ℕ} (h : ∀ x, x < n → x ∈ A → x ∈ B) (j : ℕ) :
    ∀ x, x < n → x ∈ j • A → x ∈ j • B := by
  induction j with
  | zero => exact fun _ _ => id
  | succ j ih =>
    rw [succ_nsmul,succ_nsmul]
    intro x hx hu
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hu
    exact Set.mem_add.mpr ⟨y,ih y (by omega) hy,z,h _ (by omega) hz,rfl⟩

theorem local_D {n : ℕ} (h : ∀ x, x < n → x ∈ A → x ∈ B) (j : ℕ) :
    D (j • A) n ≤ D (j • B) n :=
  div_le_div_of_nonneg_right (local_le (sum_local h j)) (Nat.cast_nonneg _)

/-- A mixed sum has at most k−1 terms from A. Pad those terms with zeros. -/
theorem mixed (hz : 0 ∈ A) (m j : ℕ) :
    j • (A ∪ Set.Iic m) ⊆ j • A + Set.Iic (j*m) := by
  induction j with
  | zero =>
    rw [zero_smul,zero_smul,zero_mul,zero_add]
    simp
  | succ j ih =>
    rw [succ_nsmul,succ_nsmul,Nat.succ_mul]
    intro x hx
    obtain ⟨y,hy,z,hz',rfl⟩ := Set.mem_add.mp hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp (ih hy)
    rcases hz' with h|h
    · exact Set.mem_add.mpr ⟨u+z,Set.mem_add.mpr ⟨u,hu,z,h,rfl⟩,v,
        le_trans hv (Nat.le_add_right _ _),by omega⟩
    · exact Set.mem_add.mpr ⟨u+0,Set.mem_add.mpr ⟨u,hu,0,hz,rfl⟩,v+z,Nat.add_le_add hv h,by omega⟩

theorem changed {m : ℕ} (h : ∀ x ∈ B, x ∈ A ∨ x ≤ m) (j : ℕ) :
    j • B ⊆ j • A ∪ ((j-1) • B + Set.Iic m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul,succ_nsmul,Nat.succ_sub_one]
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hx
    rcases h z hz with h|h
    · rcases ih hy with h'|h'
      · exact Or.inl (Set.mem_add.mpr ⟨y,h',z,h,rfl⟩)
      cases j with
      | zero => exact Or.inl (Set.mem_add.mpr ⟨y,by simpa using hy,z,h,rfl⟩)
      | succ j =>
        obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp h'
        rw [succ_nsmul]
        exact Or.inr (Set.mem_add.mpr ⟨u+z,Set.mem_add.mpr ⟨u,hu,z,hz,rfl⟩,v,hv,by omega⟩)
    · exact Or.inr (Set.mem_add.mpr ⟨y,hy,z,h,rfl⟩)

theorem shift_estimate {S T U : Set ℕ} {m : ℕ} (h : S ⊆ T ∪ (U + Set.Iic m)) (n : ℕ) :
    D S n ≤ D T n + D U n * ↑(m+1 : ℕ) := by
  let F := fun V : Set ℕ => (range n).filter (· ∈ V)
  have sub : F S ⊆ F T ∪ (F U + range (m+1)) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    rcases h hx' with hu|hu
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hu⟩)
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hu
    exact mem_union_right _ (mem_add.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr
      ((Nat.le_add_right _ _).trans_lt (mem_range.mp hx)),hy⟩,z,mem_range.mpr
      (Nat.lt_succ_of_le hz),rfl⟩)
  have hb := (card_le_card sub).trans (card_union_le _ _)
  have hc := hb.trans (Nat.add_le_add_left card_add_le _)
  rw [card_range] at hc
  unfold D
  rw [div_mul_eq_mul_div,← add_div,card_C,card_C,card_C]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hc

theorem edit_limits (hz : 0 ∈ A) (hs : Density ((k-1) • A) 0) (h : Density (k • A) a) (m : ℕ) :
    Density (k • (A ∪ Set.Iic m)) a ∧ Density (k • (A ∩ Set.Ici m)) a := by
  have he (r : ℕ) : Tendsto (fun n => D ((k-1) • A) n * ↑(r+1 : ℕ)) atTop (𝓝 0) := by
    simpa using hs.mul_const (↑(r+1 : ℕ) : ℝ)
  constructor
  · have sub : k • (A ∪ Set.Iic m) ⊆ k • A ∪ ((k-1) • A + Set.Iic ((k-1)*m+m)) := by
      intro x hx
      rcases changed (A:=A) (B:=A ∪ Set.Iic m) (m:=m) (fun _ hx => hx) k hx with h'|h'
      · exact Or.inl h'
      obtain ⟨y,hy,z,hz',rfl⟩ := Set.mem_add.mp h'
      obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp (mixed hz m _ hy)
      exact Or.inr (Set.mem_add.mpr ⟨u,hu,v+z,Nat.add_le_add hv hz',by omega⟩)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h
      (by simpa only [add_zero] using h.add (he ((k-1)*m+m)))
      (dmono (Set.nsmul_subset_nsmul_left Set.subset_union_left)) (shift_estimate sub)
  · have sub := changed (A:=A ∩ Set.Ici m) (B:=A) (m:=m) (fun x hx => by
      by_cases h : m ≤ x
      · exact Or.inl ⟨hx,h⟩
      exact Or.inr (by omega)) k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using h.sub (he m)) h
      (fun n => sub_le_iff_le_add.mpr (shift_estimate sub n))
      (dmono (Set.nsmul_subset_nsmul_left Set.inter_subset_left))

end Sumsets
