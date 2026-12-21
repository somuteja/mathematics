module

public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A weighted generating set

If every subgroup of codimension r (measured by Ω of its index) misses at least
m r entries, greedy selection gives generators of total cost at most 1/m of
the total cost. Subtract the cheapest available cost before recursing.
-/

@[expose] public section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega Classical
noncomputable section
namespace SigmaPowers

variable {G ι : Type} [AddCommGroup G] [Finite G]

theorem rank_lt {K H : AddSubgroup G} (h : K < H) :
    Ω (Nat.card K) < Ω (Nat.card H) := by
  have hl : Nat.card K < Nat.card H := lt_of_not_ge fun he =>
    h.ne (AddSubgroup.eq_of_le_of_card_ge h.le he)
  obtain ⟨n,hn⟩ := AddSubgroup.card_dvd_of_le h.le
  have h1 : 1 < n := by
    by_contra! h2
    exact hl.not_ge (hn.trans_le (by simpa using Nat.mul_le_mul_left (Nat.card K) h2))
  rw [hn, cardFactors_mul Nat.card_pos.ne' (by omega)]
  exact Nat.lt_add_of_pos_right (cardFactors_pos_iff_one_lt.mpr h1)

def DenseSeq (s : Finset ι) (f : ι → G) (m : ℝ) : Prop :=
  ∀ K : AddSubgroup G, m * ((Ω (Nat.card G) : ℝ) - Ω (Nat.card K)) ≤
    (s.filter fun i => f i ∉ K).card

private lemma greedy {s : Finset ι} {f : ι → G} {m : ℝ} (hm : 0 < m)
    (hd : DenseSeq s f m) (K : AddSubgroup G)
    (c : ι → ℝ) (hc : ∀ i ∈ s, f i ∉ K → 0 ≤ c i) :
    ∃ B : Finset ι, B ⊆ s ∧ B.card + Ω (Nat.card K) ≤ Ω (Nat.card G) ∧
      (∀ L : AddSubgroup G, K ≤ L → (∀ i ∈ B, f i ∈ L) → L = ⊤) ∧
      m * ∑ i ∈ B, c i ≤ ∑ i ∈ s with f i ∉ K, c i := by
  by_cases htop : K = ⊤
  · subst K
    exact ⟨∅, by simp, by simp, fun L h _ => top_unique h, by simp⟩
  have hlt := rank_lt (lt_top_iff_ne_top.mpr htop)
  rw [AddSubgroup.card_top] at hlt
  let A := s.filter fun i => f i ∉ K
  have ha : 0 < (A.card : ℝ) := lt_of_lt_of_le
    (mul_pos hm (sub_pos.mpr (Nat.cast_lt.mpr hlt))) (hd K)
  obtain ⟨i,hi,hmin⟩ := A.exists_min_image c (card_pos.mp (Nat.cast_pos.mp ha))
  obtain ⟨his,hiK⟩ := mem_filter.mp hi
  let H := K ⊔ AddSubgroup.closure {f i}
  have hiH : f i ∈ H := (show AddSubgroup.closure {f i} ≤ H from le_sup_right)
    (AddSubgroup.subset_closure (Set.mem_singleton _))
  have hKH : K < H := lt_of_le_not_ge le_sup_left fun h => hiK (h hiH)
  have hr := rank_lt hKH
  let A' := s.filter fun j => f j ∉ H
  have hsub : A' ⊆ A := fun j hj => mem_filter.mpr
    ⟨(mem_filter.mp hj).1, fun h => (mem_filter.mp hj).2 (hKH.le h)⟩
  obtain ⟨B,hB,hsize,hgen,hcost⟩ := greedy hm hd H (fun j => c j - c i)
    (fun j hj h => sub_nonneg.mpr (hmin j (hsub (mem_filter.mpr ⟨hj,h⟩))))
  refine ⟨insert i B, insert_subset his hB, ?_, ?_, ?_⟩
  · have := card_insert_le i B
    omega
  · intro L hL h
    exact hgen L (sup_le hL ((AddSubgroup.closure_le L).mpr
      (Set.singleton_subset_iff.mpr (h i (mem_insert_self ..)))))
      (fun j hj => h j (mem_insert_of_mem hj))
  · have hci := hc i his hiK
    have hcost' := hcost.trans (sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => sub_nonneg.mpr (hmin j hj)))
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hcost'
    have bound : m * (1 + (B.card : ℝ)) ≤ (A.card : ℝ) :=
      (mul_le_mul_of_nonneg_left (by
        have h : 1 + B.card + Ω (Nat.card K) ≤ Ω (Nat.card G) := by omega
        exact le_sub_iff_add_le.mpr (by exact_mod_cast h)) hm.le).trans (hd K)
    have hle : ∑ j ∈ insert i B, c j ≤ c i + ∑ j ∈ B, c j := by
      by_cases hi' : i ∈ B
      · rw [insert_eq_of_mem hi']; linarith
      · rw [sum_insert hi']
    exact (mul_le_mul_of_nonneg_left hle hm.le).trans (by
      change _ ≤ ∑ j ∈ A, c j
      linarith [mul_le_mul_of_nonneg_right bound hci])
termination_by Ω (Nat.card G) - Ω (Nat.card K)
decreasing_by
  have hh := rank_lt (lt_top_iff_ne_top.mpr htop)
  rw [AddSubgroup.card_top] at hh
  exact Nat.sub_lt_sub_left hh (rank_lt hKH)

theorem generators {s : Finset ι} {f : ι → G} {m : ℝ} (hm : 0 < m)
    (hd : DenseSeq s f m) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ B : Finset ι, B.card ≤ Ω (Nat.card G) ∧
      (∀ L : AddSubgroup G, (∀ i ∈ B, f i ∈ L) → L = ⊤) ∧
      m * ∑ i ∈ B, c i ≤ ∑ i ∈ s, c i := by
  obtain ⟨B,_,hsize,hgen,hcost⟩ := greedy hm hd ⊥ c (fun i _ _ => hc i)
  exact ⟨B,by simpa using hsize,fun L => hgen L bot_le,
    hcost.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hc i)⟩

/-- Maximize the number of available terms minus a penalty for the subgroup size. -/
theorem dense_subgroup {s : Finset ι} {f : ι → G} {m : ℝ} (hG : 1 < Nat.card G)
    (hne : ∀ i ∈ s, f i ≠ 0) (hs : m * Ω (Nat.card G) ≤ (s.card : ℝ)) :
    ∃ (H : AddSubgroup G) (u : Finset ι) (g : ι → H), H ≠ ⊥ ∧ u ⊆ s ∧
      (∀ i ∈ u, (g i : G) = f i) ∧ DenseSeq u g m := by
  let A := fun H : AddSubgroup G => s.filter fun i => f i ∈ H
  let w := fun H : AddSubgroup G => ((A H).card : ℝ) - m * Ω (Nat.card H)
  have ht : (⊤ : AddSubgroup G) ≠ ⊥ := fun he => by
    have h := congrArg (fun K : AddSubgroup G => Nat.card K) he
    simp only [AddSubgroup.card_top, AddSubgroup.card_bot] at h
    omega
  let : Fintype G := Fintype.ofFinite _
  let : Fintype (AddSubgroup G) := Fintype.ofInjective (fun H => (H : Set G)) SetLike.coe_injective
  let T := (univ : Finset (AddSubgroup G)).erase ⊥
  have hmem (H : AddSubgroup G) : H ∈ T ↔ H ≠ ⊥ := by simp [T]
  obtain ⟨H,hH,hmax⟩ := T.exists_max_image w ⟨⊤, (hmem _).mpr ht⟩
  have hmax' (J : AddSubgroup G) : w J ≤ w H := by
    by_cases h : J = ⊥
    · subst J
      apply le_trans _ (hmax ⊤ ((hmem _).mpr ht))
      have h0 : A ⊥ = ∅ := filter_eq_empty_iff.mpr fun i hi => by simpa using hne i hi
      simpa [w, h0, show A ⊤ = s by simp [A]] using hs
    exact hmax J ((hmem _).mpr h)
  let g (i : ι) : H := if h : f i ∈ H then ⟨f i,h⟩ else 0
  have hg (i) (hi : i ∈ A H) : (g i : G) = f i := by simp [g, (mem_filter.mp hi).2]
  refine ⟨H,A H,g,(hmem _).mp hH,filter_subset _ _,hg,?_⟩
  intro K
  have he : (A H).filter (fun i => g i ∈ K) = A (K.map H.subtype) := by
    ext i
    rw [mem_filter]
    constructor
    · rintro ⟨hi,hk⟩
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, g i,hk,hg i hi⟩
    · intro hi
      have hm := mem_filter.mp hi
      have hih : i ∈ A H := mem_filter.mpr ⟨hm.1, AddSubgroup.map_subtype_le K hm.2⟩
      refine ⟨hih, ?_⟩
      obtain ⟨x,hx,hex⟩ := hm.2
      rwa [show g i = x from Subtype.ext ((hg i hih).trans hex.symm)]
  have hc := (A H).card_filter_add_card_filter_not (fun i => g i ∈ K)
  rw [he] at hc
  have hmaxK := hmax' (K.map H.subtype)
  unfold w at hmaxK
  rw [AddSubgroup.card_map_of_injective H.subtype_injective] at hmaxK
  have hcr := congrArg (fun n : ℕ => (n : ℝ)) hc
  rw [Nat.cast_add] at hcr
  linarith

end SigmaPowers
