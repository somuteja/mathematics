module

public import ProductSets.Lucas
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Coprime.Basic

@[expose] public section

/-! # The primitive-divisor input in Section 3 -/
namespace ProductSets
open Finset
open scoped Classical

/-- Integer Lucas sequence of the first kind. -/
def lucasU (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n+1) - Q * lucasU P Q n

/-- Nondegeneracy in recurrence notation. With distinct nonzero roots,
nonvanishing at positive indices excludes a root-of-unity quotient. -/
def LucasParameters (P Q : ℤ) : Prop :=
  P ≠ 0 ∧ Q ≠ 0 ∧ IsCoprime P Q ∧ P^2 - 4*Q ≠ 0 ∧
    ∀ n : ℕ, 0 < n → lucasU P Q n ≠ 0

/-- The Lucas part of reference [1], stated as a proposition. -/
def BHV : Prop :=
  ∀ P Q : ℤ, LucasParameters P Q → ∀ n : ℕ, 30 < n →
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lucasU P Q n ∧
      ¬ (p : ℤ) ∣ (P^2 - 4*Q) * ∏ j ∈ Ico 1 n, lucasU P Q j

theorem primitive_of_bhv (ref1 : BHV) {P Q : ℤ} (h : LucasParameters P Q) :
    PrimitiveAfter (lucasU P Q) 30 := by
  intro n hn
  obtain ⟨p,hp,d,nd⟩ := ref1 P Q h n hn
  exact ⟨p,hp,d,fun m hm hmn hd => nd (dvd_mul_of_dvd_right
    (hd.trans (dvd_prod_of_mem _ (mem_Ico.mpr ⟨hm,hmn⟩))) _)⟩

/-- An even cycle with distinct labels would give equation (20), a product
identity between two disjoint nonempty sets of late indices. -/
theorem lemma_3_3 {u : ℕ → ℤ} {k : ℕ} (h : PrimitiveAfter u k)
    (S T : Finset ℕ) (hs : S.Nonempty) (ht : T.Nonempty)
    (dis : Disjoint S T) (late : ∀ n ∈ S ∪ T, k < n) :
    ∏ i ∈ S, u i ≠ ∏ i ∈ T, u i := by
  have sep (A B : Finset ℕ) (na : A.Nonempty) (nb : B.Nonempty)
      (pos : ∀ i ∈ B, k < i) (ha : k < A.max' na) (lt : B.max' nb < A.max' na) :
      ∏ i ∈ A, u i ≠ ∏ i ∈ B, u i := by
    obtain ⟨p,hp,d,nd⟩ := h _ ha
    intro eq
    have div := d.trans (dvd_prod_of_mem u (A.max'_mem na))
    rw [eq] at div
    obtain ⟨i,hi,di⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff u).mp div
    have hi' : 0 < i := Nat.zero_lt_of_lt (pos i hi)
    exact nd i hi' ((B.le_max' _ hi).trans_lt lt) di
  have ne : S.max' hs ≠ T.max' ht := fun eq =>
    disjoint_left.mp dis (S.max'_mem hs) (eq.symm ▸ T.max'_mem ht)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact (sep T S ht hs (fun _ hi => late _ (mem_union_left _ hi)) (late _ (mem_union_right _ (T.max'_mem ht))) lt).symm
  exact sep S T hs ht (fun _ hi => late _ (mem_union_right _ hi)) (late _ (mem_union_left _ (S.max'_mem hs))) lt

/-- Theorem 3.4 relative to the cited primitive-divisor theorem. -/
theorem theorem_3_4 (ref1 : BHV) {P Q : ℤ} (h : LucasParameters P Q) (B : Finset ℂ) :
    (sequenceValues (lucasU P Q) B).card < 2 * B.card + 30 :=
  lucas_bound (primitive_of_bhv ref1 h) B

end ProductSets
