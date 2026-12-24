import SumsetsII.Strict
import SumsetsII.Equal

/-! Theorem 1 of Grekos, Pandey and Somu, *Sumsets with prescribed lower
and upper asymptotic densities II*. Both versions quantify over B after A. -/
open Sumsets
open scoped Pointwise
namespace SumsetsII

/-- The finite-set version with explicit maximum and minimum. -/
theorem theorem_1_finset {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (h : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Set ℕ, ∀ (B : Finset ℕ) (hne : B.Nonempty), B.max' hne - B.min' hne = h →
      lowerDensity (k • A + (B : Set ℕ)) = a ∧ upperDensity (k • A + (B : Set ℕ)) = b := by
  have H : ∃ A : Set ℕ, ∀ B : Set ℕ, Normal B h → Pair (k • A + B) a b := by
    rcases hab.eq_or_lt with rfl|lt
    · exact equal ha hb h (by omega)
    · exact interior ha lt hb h hk
  obtain ⟨A,hA⟩ := H
  exact ⟨A,normalize hA⟩

/-- Theorem 1. For finite nonempty B the supremum and infimum are attained. -/
theorem theorem_1 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (h : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Set ℕ, ∀ B : Set ℕ, B.Finite → B.Nonempty → sSup B - sInf B = h →
      lowerDensity (k • A + B) = a ∧ upperDensity (k • A + B) = b := by
  obtain ⟨A,hA⟩ := theorem_1_finset ha hab hb h hk
  refine ⟨A,fun B hf hn hd => ?_⟩
  have he := hf.toFinset_nonempty.mpr hn
  have lo : IsLeast B (hf.toFinset.min' he) :=
    ⟨hf.mem_toFinset.mp (hf.toFinset.min'_mem he),
     fun x hx => hf.toFinset.min'_le x (hf.mem_toFinset.mpr hx)⟩
  have hi : IsGreatest B (hf.toFinset.max' he) :=
    ⟨hf.mem_toFinset.mp (hf.toFinset.max'_mem he),
     fun x hx => hf.toFinset.le_max' x (hf.mem_toFinset.mpr hx)⟩
  rw [hi.csSup_eq,lo.csInf_eq] at hd
  simpa only [hf.coe_toFinset] using hA hf.toFinset he hd

end SumsetsII
