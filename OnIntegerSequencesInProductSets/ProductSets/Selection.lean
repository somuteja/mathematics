module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Pairwise

@[expose] public section

/-! # The bipartite selection lemma -/
namespace ProductSets
open Finset
open scoped Classical

/-- Lemma 2.7. A list entry records the selected vertex of B and a witness
in A. Each witness is adjacent to its own vertex and to no earlier vertex. -/
theorem lemma_2_7 {α β : Type*} (A : Finset α) (B : Finset β) (adj : α → β → Prop)
    (d : ℕ) (deg : ∀ a ∈ A, (B.filter (adj a)).card ≤ d)
    (ne : ∀ b ∈ B, ∃ a ∈ A, adj a b) :
    ∃ l : List (β × α),
      (∀ z ∈ l, z.1 ∈ B ∧ z.2 ∈ A ∧ adj z.2 z.1) ∧
      l.Pairwise (fun x y => ¬adj y.2 x.1) ∧ B.card ≤ d * l.length := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : B.Nonempty
    · obtain ⟨b,hb⟩ := h
      obtain ⟨a,ha,hab⟩ := ne b hb
      let T := B.filter fun x => ¬adj a x
      have sub : T ⊆ B := filter_subset _ _
      have ss : T ⊂ B :=
        ⟨sub,fun le => (mem_filter.mp (le hb)).2 hab⟩
      obtain ⟨l,hl,pw,sz⟩ := ih T ss
        (fun x hx => (card_le_card (filter_subset_filter (adj x) sub)).trans (deg x hx))
        (fun x hx => ne x (sub hx))
      refine ⟨l ++ [(b,a)],?_,?_,?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact ⟨sub (hl z hz).1,(hl z hz).2⟩
        · rw [List.mem_singleton.mp hz]
          exact ⟨hb,ha,hab⟩
      · rw [List.pairwise_append]
        refine ⟨pw,by simp,?_⟩
        intro z hz y hy
        rw [List.mem_singleton.mp hy]
        exact (mem_filter.mp (hl z hz).1).2
      · have eq : (B.filter (adj a)).card + T.card = B.card :=
          card_filter_add_card_filter_not _
        rw [List.length_append,List.length_singleton,Nat.mul_succ]
        have := deg a ha
        omega
    · exact ⟨[],by simp [not_nonempty_iff_eq_empty.mp h]⟩

end ProductSets
