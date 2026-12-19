module

public import Tupper.Formula

/-! The introductory formulas (1) and (2)–(4) on their respective rectangles. -/
@[expose] public section
namespace Tupper
noncomputable section

/-- Tupper's original test (1). -/
def monochrome (x y : ℝ) : Prop :=
  (1 : ℝ) / 2 < (bit ((⌊y / 17⌋ : ℝ) *
    (2 : ℝ) ^ (-17 * ⌊x⌋ - ⌊y⌋ % 17)) : ℝ)

def monoShape : Shape 1 := ![106, 17]

def monoPosition (v : Cell 1) : ℤ := 17 * v 0 + v 1

def monoPayload {S : Set (Cell 1)} (hs : S ⊆ grid monoShape) : ℕ :=
  ∑ v ∈ ((grid_finite monoShape).subset hs).toFinset, (2 : ℕ) ^ (monoPosition v).toNat

/-- Universality for (1), using consecutive blocks of 17 bits. -/
theorem original {S : Set (Cell 1)} (hs : S ⊆ grid monoShape) :
    ∃ k : ℕ, k = 17 * monoPayload hs ∧ ∀ x y : ℝ,
      (monochrome x y ∧ x ∈ Set.Ico (0 : ℝ) 106 ∧ y - k ∈ Set.Ico (0 : ℝ) 17) ↔
        ![⌊x⌋, ⌊y - k⌋] ∈ S := by
  let s := ((grid_finite monoShape).subset hs).toFinset
  let k := 17 * monoPayload hs
  refine ⟨k, rfl, ?_⟩
  intro x y
  have mem (v : Cell 1) : v ∈ s ↔ v ∈ S := Set.Finite.mem_toFinset _
  have bound (v : Cell 1) (hv : v ∈ S) : 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 1 < 17 := by
    have h := hs hv
    exact ⟨(h 0).1, (h 1).1, by simpa [monoShape] using (h 1).2⟩
  have hn : ∀ v ∈ s, 0 ≤ monoPosition v := by
    intro v h
    have := bound v ((mem v).mp h)
    unfold monoPosition
    omega
  have uniq (v w : Cell 1) (hv : 0 ≤ v 1 ∧ v 1 < 17) (hw : 0 ≤ w 1 ∧ w 1 < 17)
      (h : monoPosition v = monoPosition w) : v = w := by
    unfold monoPosition at h
    exact funext (Fin.forall_fin_two.mpr ⟨by omega, by omega⟩)
  have hi : Set.InjOn monoPosition ↑s := fun v hv w hw =>
    uniq v w (bound v ((mem v).mp hv)).2 (bound w ((mem w).mp hw)).2
  have test (hy : y - k ∈ Set.Ico (0 : ℝ) 17) :
      monochrome x y ↔ ![⌊x⌋, ⌊y - k⌋] ∈ S := by
    obtain ⟨hq, hr⟩ := block (R := 17) (q := monoPayload hs) (x := y) (by
      simpa [k] using hy)
    norm_num only [Nat.cast_ofNat, Int.cast_natCast] at hq hr
    have he : -17 * ⌊x⌋ - ⌊y - k⌋ = -monoPosition ![⌊x⌋, ⌊y - k⌋] := by
      simp [monoPosition, add_comm, sub_eq_add_neg]
    unfold monochrome
    rw [hq, hr, Int.cast_natCast, he, monoPayload, read_sum s monoPosition hn hi]
    constructor
    · rintro ⟨v, hv, hp⟩
      have hv' := (mem v).mp hv
      have eq := uniq v ![⌊x⌋, ⌊y - k⌋] (bound v hv').2
        ⟨Int.floor_nonneg.mpr hy.1, Int.floor_lt.mpr (by norm_num; exact hy.2)⟩ hp
      exact eq ▸ hv'
    · exact fun h => ⟨_, (mem _).mpr h, rfl⟩
  constructor
  · exact fun h => (test h.2.2).mp h.1
  · intro h
    have hbox := hs h
    have hx : x ∈ Set.Ico (0 : ℝ) 106 := by
      simpa [monoShape, Set.mem_Ico, Int.floor_nonneg, Int.floor_lt] using hbox 0
    have hy : y - k ∈ Set.Ico (0 : ℝ) 17 := by
      obtain ⟨h₀, h₁⟩ : 0 ≤ ⌊y - k⌋ ∧ ⌊y - k⌋ < 17 := hbox 1
      exact ⟨Int.floor_nonneg.mp h₀, by simpa using Int.floor_lt.mp h₁⟩
    exact ⟨(test hy).mpr h, hx, hy⟩

/-- Equations (2), (3), (4) with i = 1, 2, 3, respectively. -/
def rgb (i : ℕ) (x y : ℝ) : Prop :=
  (1 : ℝ) / 2 < (bit ((⌊y / 68⌋ : ℝ) *
    (2 : ℝ) ^ (-(68 : ℤ)^2 * ⌊x⌋ - 68 * (⌊y⌋ % 68) - i)) : ℝ)

def rgbShape : Shape 1 := ![50, 15]

theorem rgb_formula (i : ℕ) (x y : ℝ) :
    (1 : ℝ) / 2 < (formula (radix rgbShape 3) i ![x,y] : ℝ) ↔ rgb i x y := by
  have hr : radix rgbShape 3 = 68 := by simp [radix, rgbShape, Fin.sum_univ_two]
  have hl : Fin.last 1 = 1 := rfl
  rw [hr]
  unfold formula address
  rw [Fin.sum_univ_two]
  norm_num [rgb, probe, hl]
  ring_nf

theorem three_colours {S : Fin 3 → Set (Cell 1)} (hs : ∀ i, S i ⊆ grid rgbShape) :
    ∃ k : ℕ, k = 68 * payload hs ∧ ∀ (i : Fin 3) (x y : ℝ),
      (rgb (i.val + 1) x y ∧ x ∈ Set.Ico (0 : ℝ) 50 ∧ y - k ∈ Set.Ico (0 : ℝ) 15) ↔
        ![⌊x⌋, ⌊y - k⌋] ∈ S i := by
  have ha : ∀ j, 0 < rgbShape j := by simp [rgbShape, Fin.forall_fin_two]
  have hr : radix rgbShape 3 = 68 := by simp [radix, rgbShape, Fin.sum_univ_two]
  refine ⟨shift hs, by rw [shift, hr], ?_⟩
  intro i x y
  have h := Set.ext_iff.mp (graph_eq (by decide) ha hs i) ![x,y]
  have hl : Fin.last 1 = 1 := rfl
  have hv : voxel (shift hs) ![x,y] = ![⌊x⌋, ⌊y - shift hs⌋] := by
    funext j
    revert j
    simp [Fin.forall_fin_two, voxel, unshift, hl]
  simp only [graph, Set.mem_ofPred_eq, rgb_formula, hv] at h
  simpa [window, Fin.forall_fin_two, unshift, hl, rgbShape] using h

end
end Tupper
