module

public import GaussianWalks.Crossing
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace GaussianWalks

/-- Rotate at a lowest point. The resulting walk uses two translated copies of
the original. Interlacing with its translate by d forces one of three gaps. -/
private theorem rotate {S : Set Point} {a u : Point} {d m : ℤ}
    (hd : 0 < d) (hm : d < m) (h : ∀ x ∈ S, u.2 ≤ x.2)
    (p : Route S a u) (q : Route S u (shift m a)) :
    Has S d ∨ Has S (m-d) ∨ Has S (m+d) := by
  let T := S ∪ shift m '' S
  have r : Route T u (shift m u) :=
    (q.mono Set.subset_union_left).trans ((p.shifted m).mono Set.subset_union_right)
  have low : ∀ x ∈ T, u.2 ≤ x.2 := by
    rintro x (hx | ⟨x,hx,rfl⟩) <;> exact h x hx
  obtain ⟨_,⟨x,hx,rfl⟩,hy⟩ := crossing r (r.shifted d) u.2 low
    (by rintro _ ⟨z,hz,rfl⟩; exact low z hz) rfl rfl rfl rfl
    (by simp [shift,hd]) (by simp [shift,hm]) (by simp [shift,hd])
  rcases hx with hx | ⟨z,hz,rfl⟩ <;> rcases hy with hy | ⟨w,hw,hw'⟩
  · exact .inl ⟨_,hx,hy⟩
  · refine .inr (.inl ⟨_,hw,?_⟩)
    convert hx using 1
    simp only [shift,Prod.mk.injEq] at *
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · refine .inr (.inr ⟨_,hz,?_⟩)
    simpa [shift,add_assoc] using hy
  · refine .inl ⟨_,hz,?_⟩
    convert hw using 1
    simp only [shift,Prod.mk.injEq] at *
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- Divisibility obstruction, proved here without assuming the earlier paper.
Use a shortest interval witnessing any positive multiple of d. -/
theorem divisor {S : Set Point} {a : Point} {d k : ℤ} (hd : 0 < d) (hk : 0 < k)
    (p : Route S a (shift (k*d) a)) : Has S d := by
  classical
  obtain ⟨z,l,w,ha,hb,hs⟩ := p.sequence
  let bad (t : ℕ) := ∃ i j : ℕ, ∃ m : ℤ, i ≤ l ∧ j ≤ l ∧ max i j - min i j = t ∧
    0 < m ∧ z j = shift (m*d) (z i)
  have ex : ∃ t, bad t := ⟨l,0,l,k,by omega,le_rfl,by simp,hk,by rw [ha,hb]⟩
  obtain ⟨i,j,m,hi,hj,ht,hm,he⟩ := Nat.find_spec ex
  let L := min i j
  let U := max i j
  let B : Set Point := {x | ∃ t, L ≤ t ∧ t ≤ U ∧ z t = x}
  have hU : U ≤ l := max_le hi hj
  have unique (s : ℤ) (hpos : 0 < s) (hgap : Has B (s*d)) : s*d = m*d := by
    obtain ⟨x,⟨a,ha₁,ha₂,rfl⟩,b,hb₁,hb₂,hab⟩ := hgap
    have hlen := Nat.find_min' ex (m := max a b - min a b)
      ⟨a,b,s,by omega,by omega,rfl,hpos,hab⟩
    have hh : a = i ∧ b = j ∨ a = j ∧ b = i := by unfold L U at *; omega
    have := mul_pos hpos hd
    have := mul_pos hm hd
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [shift,Prod.ext_iff] at hab he <;> omega
  have sub : B ⊆ S := by
    rintro _ ⟨t,_,ht,rfl⟩
    exact hs ⟨_,le_trans ht hU,rfl⟩
  have finish (h : Has B d) : Has S d := by
    obtain ⟨x,hx,hy⟩ := h
    exact ⟨_,sub hx,sub hy⟩
  have initial (t) (h₁ : L ≤ t) (h₂ : t ≤ U) : Route B (z L) (z t) := by
    induction t, h₁ using Nat.le_induction with
    | base => exact .start ⟨_,le_rfl,h₂,rfl⟩
    | succ t h ih => exact .next (ih (by omega)) (w t (by omega)) ⟨_,by omega,h₂,rfl⟩
  obtain ⟨b,hb',hmin⟩ := Finset.exists_min_image
    ((Finset.range (U+1)).filter (L ≤ ·)) (fun t => (z t).2)
    ⟨i, by simp [L,U]; omega⟩
  simp only [Finset.mem_filter,Finset.mem_range] at hb' hmin
  have low : ∀ x ∈ B, (z b).2 ≤ x.2 := by
    rintro _ ⟨t,ht,ht',rfl⟩
    exact hmin t ⟨by omega,ht⟩
  have pb := initial b hb'.2 (by omega)
  have pi := initial i (min_le_left ..) (le_max_left ..)
  have pj := initial j (min_le_right ..) (le_max_right ..)
  rw [he] at pj
  by_cases h : m = 1
  · rw [h,one_mul] at pj
    exact finish ⟨_,pi.ends.2,pj.ends.2⟩
  have hmd : d < m*d := by nlinarith [show 2 ≤ m by omega]
  rcases rotate hd hmd low (pi.symm.trans pb) (pb.symm.trans pj) with h | h | h
  · exact finish h
  · rw [show m*d-d = (m-1)*d by ring] at h
    linarith [unique (m-1) (by omega) h]
  · rw [show m*d+d = (m+1)*d by ring] at h
    linarith [unique (m+1) (by omega) h]

end GaussianWalks
