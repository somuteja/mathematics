module

public import GaussianWalks.Main

@[expose] public section

namespace GaussianWalks

/-- A horizontal displacement between two entries, in either time order. -/
def Occurs (z : ℕ → ℤ × ℤ) (l n : ℕ) : Prop :=
  ∃ i ≤ l, ∃ j ≤ l, (z j).1 - (z i).1 = (n : ℤ) ∧ (z j).2 = (z i).2

theorem occurs_iff {z l n} : Occurs z l n ↔ Has (trace z l) n := by
  constructor
  · rintro ⟨i,hi,j,hj,hx,hy⟩
    exact ⟨_,⟨i,hi,rfl⟩,j,hj,Prod.ext (by dsimp [shift]; omega) hy⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,j,hj,h⟩
    simp only [shift,Prod.ext_iff] at h
    exact ⟨i,hi,j,hj,by omega,h.2⟩

/-- Theorem 2.1 stated directly in terms of pairs of indices and unit steps. -/
theorem unavoidable_iff {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (∀ (z : ℕ → ℤ × ℤ) (l : ℕ),
      (∀ i < l, ((z (i+1)).1 - (z i).1)^2 + ((z (i+1)).2 - (z i).2)^2 = 1) →
      Occurs z l n → Occurs z l d) ↔
    |remainder n d| + 1 ≤ (quotient n d : ℤ) := by
  rw [← theorem_2_1 hn hd,mem_A_iff_sequence hd]
  simp only [Walk,step_iff,occurs_iff]

def OccursInf (z : ℕ → ℤ × ℤ) (n : ℕ) : Prop :=
  ∃ i j, (z j).1 - (z i).1 = (n : ℤ) ∧ (z j).2 = (z i).2

/-- One can also quantify over infinite sequences. After a finite witness,
repeat its final edge back and forth so the range stays unchanged. -/
theorem infinite_iff {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (∀ z : ℕ → ℤ × ℤ, (∀ i, Step (z i) (z (i+1))) → OccursInf z n → OccursInf z d) ↔
    |remainder n d| + 1 ≤ (quotient n d : ℤ) := by
  rw [← theorem_2_1 hn hd,mem_A_iff_sequence hd]
  constructor
  · intro h z l w ho
    obtain ⟨i,hi,j,hj,hx,hy⟩ := occurs_iff.mpr ho
    have hl : 0 < l := by
      by_contra! hw
      rw [show i = j by omega] at hx
      omega
    let f (t : ℕ) := if t ≤ l then t else l - (t-l)%2
    have hf (t) : f t ≤ l := by unfold f; split <;> omega
    have he (t) (ht : t ≤ l) : f t = t := ite_eq_left ht
    have walk : ∀ t, Step (z (f t)) (z (f (t+1))) := by
      intro t
      by_cases ht : t < l
      · rw [he t (by omega),he _ ht]; exact w t ht
      have hs := w (l-1) (by omega)
      rw [Nat.sub_add_cancel hl] at hs
      have hcases : f t = l-1 ∧ f (t+1) = l ∨ f t = l ∧ f (t+1) = l-1 := by
        unfold f
        split_ifs <;> omega
      rcases hcases with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> unfold Step at * <;> tauto
    obtain ⟨a,b,hx',hy'⟩ := h (fun t => z (f t)) walk
      ⟨i,j,by simpa only [he i hi,he j hj] using hx,by simpa only [he i hi,he j hj] using hy⟩
    exact occurs_iff.mp ⟨_,hf a,_,hf b,hx',hy'⟩
  · rintro h z w ⟨i,j,hx,hy⟩
    obtain ⟨a,_,b,_,hx',hy'⟩ := occurs_iff.mpr (h z (max i j) (fun t _ => w t)
      (occurs_iff.mp ⟨i,le_max_left ..,j,le_max_right ..,hx,hy⟩))
    exact ⟨a,b,hx',hy'⟩

end GaussianWalks
