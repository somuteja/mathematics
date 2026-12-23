module

public import Complements.Density

/-! Translation invariance, the normalization of B, and Property (iii). -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical Pointwise
namespace Complements

theorem HasDensity.translate {S : Set ℕ} {d : ℝ} (h : HasDensity S d) (t : ℕ) :
    HasDensity ((fun n => n + t) '' S) d := by
  let T := (fun n => n + t) '' S
  have hc (n : ℕ) : count T (t+n) = count T t + count S n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm : t + n + 1 ∈ T ↔ n + 1 ∈ S := by
        constructor
        · rintro ⟨m, hmem, he⟩
          change m + t = t + n + 1 at he
          rwa [show n+1 = m by omega]
        · exact fun hmem => ⟨n+1, hmem, by dsimp; omega⟩
      rw [← Nat.add_assoc, count_succ, count_succ S, ih]
      simp only [hm]
      rw [add_assoc]
  have hb (n : ℕ) :
      count S n - t ≤ count T n ∧ count T n ≤ count S n + t := by
    have h₁ := count_step T (show n ≤ t + n by omega)
    have h₂ := count_step T (Nat.zero_le t)
    rw [hc, Nat.cast_add] at h₁
    simp only [count_zero, Nat.cast_zero] at h₂
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hz : Tendsto (fun x : ℝ => (t : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold HasDensity at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using h.sub hz) (by simpa only [add_zero] using h.add hz)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simpa only [sub_div] using div_le_div_of_nonneg_right (hb ⌊x⌋₊).1 hx.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simpa only [add_div] using div_le_div_of_nonneg_right (hb ⌊x⌋₊).2 hx.le

/-- Lemma 3.1. It suffices to solve the case min B = 0. -/
theorem lemma_3_1 {α : ℝ}
    (h : ∀ C : Set ℕ, C.Finite → 0 ∈ C → ∃ A : Set ℕ, HasDensity (A + C) α)
    {B : Set ℕ} (hf : B.Finite) (hne : B.Nonempty) :
    ∃ A : Set ℕ, HasDensity (A + B) α := by
  let m := Nat.find hne
  let C := (fun b => b - m) '' B
  have hm (b : ℕ) (hb : b ∈ B) : m ≤ b := Nat.find_min' hne hb
  have hz : 0 ∈ C := ⟨m, Nat.find_spec hne, Nat.sub_self _⟩
  obtain ⟨A, hA⟩ := h C (hf.image _) hz
  have he : A + B = (fun n => n + m) '' (A + C) := by
    ext n
    constructor
    · intro hn
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hn
      exact ⟨a + (b-m), Set.mem_add.mpr ⟨a, ha, b-m, ⟨b, hb, rfl⟩, rfl⟩,
        by simp only [Nat.add_assoc, Nat.sub_add_cancel (hm b hb)]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Set.mem_add.mp hx
      exact Set.mem_add.mpr ⟨a, ha, b, hb,
        by simp only [Nat.add_assoc, Nat.sub_add_cancel (hm b hb)]⟩
  exact ⟨A, he.symm ▸ hA.translate m⟩

/-- Property (iii) with a = n+1. -/
theorem property_iii {A B : Set ℕ} (hB : 0 ∈ B) {n : ℕ} (hn : 0 < n)
    (ha : n+1 ∈ A) :
    count (A+B) n / n ≤ count (A+B) (n+1) / (↑(n+1) : ℝ) := by
  have h : n+1 ∈ A+B := Set.mem_add.mpr ⟨n+1, ha, 0, hB, rfl⟩
  rw [count_succ, ite_eq_left h, Nat.cast_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hc := (count_step (A+B) (Nat.zero_le n)).2
  simp only [count_zero, Nat.cast_zero] at hc
  linarith

end Complements
