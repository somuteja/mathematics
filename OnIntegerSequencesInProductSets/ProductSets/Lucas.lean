module

public import ProductSets.Cuts
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # Section 3. Primitive divisors and the Lucas bound -/

namespace ProductSets
open Finset
open scoped Classical

/-- Exactly the part of the primitive divisor theorem used in the paper.
No restriction at index zero, which is outside the sequence being counted. -/
def PrimitiveAfter (u : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ n > k, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ u n ∧
    ∀ m : ℕ, 0 < m → m < n → ¬(p : ℤ) ∣ u m

/-- The edge bound of Lemma 3.3, for any finite selection of late indices. -/
theorem late_bound {u : ℕ → ℤ} {k : ℕ} (h : PrimitiveAfter u k)
    (B : Finset ℂ) (E : Finset ℕ)
    (late : ∀ i ∈ E, k < i) (mem : ∀ i ∈ E, InProduct B (u i)) :
    E.card ≤ 2 * B.card - 1 := by
  rw [← one_mul (2 * B.card - 1)]
  apply product_bound B E u 1 mem
  intro T ht ne
  have hm := T.max'_mem ne
  obtain ⟨p,hp,hd,fresh⟩ := h _ (late _ (ht hm))
  refine ⟨p,hp,⟨_,hm,hd⟩,le_trans (card_le_card ?_) (card_singleton (T.max' ne)).le⟩
  intro i hi
  obtain ⟨hi,hd'⟩ := mem_filter.mp hi
  exact mem_singleton.mpr ((T.le_max' i hi).eq_or_lt.resolve_right
    (fun lt => fresh i (Nat.zero_lt_of_lt (late _ (ht hi))) lt hd'))

/-- Distinct sequence values in the complex product set, with indices starting at one. -/
noncomputable def sequenceValues (u : ℕ → ℤ) (B : Finset ℂ) : Finset ℂ :=
  ((B ×ˢ B).image fun t => t.1 * t.2).filter fun z => ∃ n : ℕ, 0 < n ∧ (u n : ℂ) = z

theorem count_with_prefix {u : ℕ → ℤ} {k : ℕ} (B : Finset ℂ)
    (late : ∀ E : Finset ℕ, (∀ i ∈ E, k < i) → (∀ i ∈ E, InProduct B (u i)) →
      E.card ≤ 2 * B.card - 1) :
    (sequenceValues u B).card ≤ 2 * B.card - 1 + k := by
  let A := sequenceValues u B
  have pick : ∀ z ∈ A, ∃ n : ℕ, 0 < n ∧ (u n : ℂ) = z := fun _ hz => (mem_filter.mp hz).2
  choose! n hn he using pick
  let E := A.image n
  have en : E.card = A.card := card_image_of_injOn (by
    intro x hx y hy eq
    rw [← he x hx, ← he y hy, eq])
  have rep : ∀ i ∈ E, 0 < i ∧ InProduct B (u i) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    refine ⟨hn z hz, ?_⟩
    rw [he z hz]
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    exact ⟨x,(mem_product.mp hp).1,y,(mem_product.mp hp).2,rfl⟩
  have a := late (E.filter fun i => k < i)
    (fun _ hi => (mem_filter.mp hi).2) (fun i hi => (rep i (mem_filter.mp hi).1).2)
  have b : (E.filter fun i => ¬k < i).card ≤ k := by
    apply le_trans (card_le_card (t := Icc 1 k) ?_) (by simp)
    intro i hi
    exact mem_Icc.mpr ⟨(rep i (mem_filter.mp hi).1).1,le_of_not_gt (mem_filter.mp hi).2⟩
  change A.card ≤ _
  rw [← en, ← card_filter_add_card_filter_not (s := E) (fun i => k < i)]
  exact Nat.add_le_add a b

theorem primitive_bound {u : ℕ → ℤ} {k : ℕ} (h : PrimitiveAfter u k) (B : Finset ℂ) :
    (sequenceValues u B).card ≤ 2 * B.card - 1 + k :=
  count_with_prefix B (late_bound h B)

/-- Theorem 3.4 with the conclusion used from Bilu–Hanrot–Voutier [1] explicit. -/
theorem lucas_bound {u : ℕ → ℤ} (hBHV : PrimitiveAfter u 30) (B : Finset ℂ) :
    (sequenceValues u B).card < 2 * B.card + 30 := by
  by_cases hb : B = ∅
  · simp [hb, sequenceValues]
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hb)
  have := primitive_bound hBHV B
  omega

end ProductSets
