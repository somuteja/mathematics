import Sumsets.Edits

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

variable {A B : Set ℕ} {a b : ℝ} {k : ℕ}

/-- Between successive cutoffs alternate the lower and upper sets.
Each new cutoff is chosen after the finite-edit error has become small. -/
theorem alternate (sub : A ⊆ B)
    (la : Density (k • A) a) (ub : Density (k • B) b)
    (lo : ∀ m, Density (k • (A ∪ Set.Iic m)) a)
    (hi : ∀ m, Density (k • (B ∩ Set.Ici m)) b) :
    ∃ S : Set ℕ, Pair (k • S) a b := by
  have ex (i m : ℕ) : ∃ n > m, (i+1)*m < n ∧
      D (k • (A ∪ Set.Iic m)) n < a+1/((i:ℝ)+1) ∧
      b-1/((i:ℝ)+1) < D (k • (B ∩ Set.Ici m)) n := by
    have hp : 0 < 1/((i:ℝ)+1) := by positivity
    exact ((eventually_gt_atTop m).and ((eventually_gt_atTop ((i+1)*m)).and
      (((lo m).eventually_lt_const (lt_add_of_pos_right a hp)).and
        ((hi m).eventually_const_lt (sub_lt_self b hp))))).exists
  choose next hn using ex
  let f : ℕ → ℕ := Nat.rec 1 (fun i m => next i m)
  have inc : StrictMono f := strictMono_nat_of_lt_succ fun i => (hn i (f i)).1
  let W : Set ℕ := {x | ∃ i, f (2*i+1) ≤ x ∧ x < f (2*i+2)}
  let S := A ∪ (B ∩ W)
  have hA : A ⊆ S := Set.subset_union_left
  have hB : S ⊆ B := Set.union_subset sub Set.inter_subset_left
  have hc (i : ℕ) : D (k • S) (f (2*i+1)) < a+1/((↑(2*i : ℕ):ℝ)+1) := by
    refine lt_of_le_of_lt (local_D (A:=S) (B:=A ∪ Set.Iic (f (2*i))) ?_ k)
      (hn (2*i) (f (2*i))).2.2.1
    rintro x hx (hx'|⟨_,j,hl,hr⟩)
    · exact Or.inl hx'
    have hj : 2*j+1 < 2*i+1 := inc.lt_iff_lt.mp (hl.trans_lt hx)
    exact Or.inr (hr.le.trans (inc.monotone (by omega : 2*j+2 ≤ 2*i)))
  have hd (i : ℕ) : b-1/((↑(2*i+1 : ℕ):ℝ)+1) < D (k • S) (f (2*i+2)) := by
    refine lt_of_lt_of_le (hn (2*i+1) (f (2*i+1))).2.2.2 (local_D ?_ k)
    exact fun x hx h => Or.inr ⟨h.1,i,h.2,hx⟩
  have small' : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (small 1).comp (tendsto_add_atTop_nat 1)
  refine ⟨S,pair_of ?_ ?_ ?_ ?_⟩
  · intro x hx
    filter_upwards [la.eventually_const_lt hx] with n h using
      h.trans_le (dmono (Set.nsmul_subset_nsmul_left hA) n)
  · intro x hx
    filter_upwards [ub.eventually_lt_const hx] with n h using
      lt_of_le_of_lt (dmono (Set.nsmul_subset_nsmul_left hB) n) h
  · intro x hx N
    obtain ⟨M,hM⟩ := eventually_atTop.mp (small'.eventually_lt_const (sub_pos.mpr hx))
    let i := N+M
    exact ⟨_,le_trans (by unfold i; omega : N ≤ 2*i+1) (inc.id_le _),
      (hc i).trans (by linarith [hM (2*i) (by unfold i; omega)])⟩
  · intro x hx N
    obtain ⟨M,hM⟩ := eventually_atTop.mp (small'.eventually_lt_const (sub_pos.mpr hx))
    let i := N+M
    exact ⟨_,le_trans (by unfold i; omega : N ≤ 2*i+2) (inc.id_le _),
      lt_trans (by linarith [hM (2*i+1) (by unfold i; omega)]) (hd i)⟩

theorem finite_head (m k : ℕ) : Density (k • (∅ ∪ Set.Iic m : Set ℕ)) 0 := by
  simp only [Set.empty_union]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (small ↑(k*m+1 : ℕ))
  · intro n
    exact div_nonneg (bounds _ _).1 (Nat.cast_nonneg _)
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact enclosed (fun x hx hn => Nat.lt_succ_of_le
    (before (A:=Set.Iic m) (fun _ h _ => h) k x hx hn))

theorem full_tail (m : ℕ) (hk : 1 ≤ k) :
    Density (k • (Set.univ ∩ Set.Ici m : Set ℕ)) 1 := by
  simp only [Set.univ_inter]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (small ↑(k*m : ℕ)))
    tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop m] with n hn hm
    have h := interval_power (k:=k) (A:=Set.Ici m) hm (fun _ h => h.1)
    have he := filled (l:=k*m) (r:=n) (A:=k • Set.Ici m)
      (fun x hx => h ⟨hx.1,hx.2.trans (Nat.le_mul_of_pos_left _ hk)⟩)
    rw [D,le_div_iff₀ (by positivity : (0:ℝ) < n),sub_mul,div_mul_cancel₀ _ (by positivity),one_mul]
    exact he
  filter_upwards [eventually_gt_atTop 0] with n hn using (unitD _ hn).2

theorem lemma_3 (hk : 2 ≤ k) (ha : 0 < a) (ha' : a < 1) :
    (∃ A₁ : Set ℕ, Pair (k • A₁) 0 a) ∧ (∃ A₂ : Set ℕ, Pair (k • A₂) a 1) := by
  have hk' : 1 ≤ k := by omega
  obtain ⟨A,hz,hs,h⟩ := sparse hk' ha ha'
  have h0 : Density (k • (∅ : Set ℕ)) 0 := by
    have e : k • (∅ : Set ℕ) = ∅ := by
      cases k with
      | zero => omega
      | succ j => simp [succ_nsmul]
    rw [e]; exact of_old Complements.density_empty
  have h1 : Density (k • (Set.univ : Set ℕ)) 1 := by simpa using full_tail 0 hk'
  exact ⟨alternate (Set.empty_subset A) h0 h (fun m => finite_head m k)
    (fun m => (edit_limits hz hs h m).2),
    alternate (Set.subset_univ A) h h1 (fun m => (edit_limits hz hs h m).1)
      (fun m => full_tail m hk')⟩

end Sumsets
