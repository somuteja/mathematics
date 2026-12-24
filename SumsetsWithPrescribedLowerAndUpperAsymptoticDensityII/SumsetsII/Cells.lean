module
public import SumsetsII.Intervals

/-! Lemma 2.2. One repeated index works throughout each trimmed cell. -/
@[expose] public section
noncomputable section
open Set Filter Complements Complements.Paper
open scoped Classical Pointwise
namespace SumsetsII

def restricted (θ δ : ℝ) := selected θ (Ioo 0 δ)

theorem restricted_eq {θ : ℝ} (hi : Irrational θ) (δ : ℝ) :
    restricted θ δ = beatty θ δ := by
  unfold restricted selected beatty strip
  congr 1
  ext n
  constructor
  · exact fun h => ⟨h.1, h.2.1.le, h.2.2⟩
  · intro h
    refine ⟨h.1, lt_of_le_of_ne h.2.1 ?_, h.2.2⟩
    intro e
    exact h.1.ne (phase_injective hi (by simpa [phase] using e : phase θ 0 = phase θ n))

def cell (m δ ε : ℝ) (j : ℕ) : Set ℝ :=
  Ioo (m + ε + j*δ) (m - ε + (j+1:ℝ)*δ)

variable {θ δ ε : ℝ} {k b : ℕ}

/-- First subtract the shift. The residual phase is positive, so there is no borrow. -/
private theorem remove_shift (hp : 1 < θ) {n : ℕ} (hn : b < n)
    (h : phase θ b < phase θ n) :
    term θ (n-b) + term θ b = term θ n ∧ phase θ (n-b) = phase θ n - phase θ b := by
  have ht : term θ b ≤ term θ n := (floor_strictMono hp.le).monotone hn.le
  have e : θ * ↑(n-b) = (↑(term θ n - term θ b) : ℝ) + (phase θ n - phase θ b) := by
    rw [Nat.cast_sub hn.le,Nat.cast_sub ht]
    have hp' : 0 < θ := by linarith
    linarith [decompose hp' n,decompose hp' b]
  obtain ⟨h₁,h₂⟩ := split_unique e (sub_nonneg.mpr h.le)
    (by linarith [phase_lt_one θ n,phase_nonneg θ b])
  exact ⟨by rw [h₁,Nat.sub_add_cancel ht],h₂⟩

theorem cell_finite (hi : Irrational θ) (hp : 1 < θ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε) {j : ℕ} (hj : j < k) (b : ℕ) :
    (selected θ (cell (phase θ b) δ ε j) \
      (k • restricted θ δ + {term θ b})).Finite := by
  rw [restricted_eq hi]
  cases k with
  | zero => omega
  | succ p =>
    have aux : ∃ M : ℕ, ∀ n > M, phase θ n ∈ cell (phase θ b) δ ε j →
        term θ n ∈ (p+1) • beatty θ δ + {term θ b} := by
      by_cases hz : p = 0
      · subst p
        have : j = 0 := by omega
        subst j
        refine ⟨b,fun n hn hu => ?_⟩
        simp only [cell,mem_Ioo,Nat.cast_zero] at hu
        obtain ⟨h₁,h₂⟩ := remove_shift hp hn (by linarith)
        rw [Nat.zero_add, one_smul]
        exact Set.mem_add.mpr ⟨_,⟨n-b,⟨by omega,phase_nonneg _ _,by linarith⟩,rfl⟩,
          _,Set.mem_singleton _,h₁⟩
      have hj' : (j:ℝ)*δ ≤ p*δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ hj) hd.le
      obtain ⟨r,hr,hδ,hl,hu⟩ := cell_index hi hd hd' (Nat.pos_of_ne_zero hz)
        (l:=ε+j*δ) (w:=δ-2*ε) (by positivity) (by linarith) (by linarith)
      refine ⟨p*r+b,fun n hn h => ?_⟩
      obtain ⟨hlo,hup⟩ := h
      have hj₀ : 0 ≤ (j:ℝ)*δ := by positivity
      obtain ⟨h₁,h₂⟩ := remove_shift hp (show b < n by omega) (by linarith)
      have hrem := beatty_remainder (by linarith : 0 < θ) hd' hr hδ
        (show p*r < n-b by omega) (by linarith) (by linarith)
      exact Set.mem_add.mpr ⟨_,hrem,_,Set.mem_singleton _,h₁⟩
    obtain ⟨M,hM⟩ := aux
    apply ((finite_Iic M).image (term θ)).subset
    rintro _ ⟨⟨n,⟨_,h⟩,rfl⟩,hne⟩
    exact ⟨n,le_of_not_gt fun hn => hne (hM n hn h),rfl⟩

/-- Lemma 2.2. The same argument works for k = 1, with no repeated terms.
No upper bound on the translated strip is needed for this inclusion. -/
theorem lemma_2_2 (hi : Irrational θ) (hp : 1 < θ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (k b : ℕ) (he : 0 < ε) :
    (selected θ (⋃ j ∈ Finset.range k, cell (phase θ b) δ ε j) \
      (k • restricted θ δ + {term θ b})).Finite := by
  apply ((Finset.range k).finite_toSet.biUnion (fun j hj =>
    cell_finite hi hp hd hd' he (Finset.mem_range.mp hj : j < k) b)).subset
  rintro _ ⟨⟨n,⟨hn,h⟩,rfl⟩,he'⟩
  obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp h
  exact mem_iUnion₂.mpr ⟨j,hj,⟨n,⟨hn,hc⟩,rfl⟩,he'⟩

end SumsetsII
