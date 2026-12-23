module

public import GaussianWalks.Divisor

@[expose] public section

namespace GaussianWalks

private theorem closer (b : Point) (x y : ℤ) (h : b ≠ (x,y)) :
    ∃ c, Step b c ∧ (c.1-x).natAbs + (c.2-y).natAbs <
      (b.1-x).natAbs + (b.2-y).natAbs := by
  simp only [Ne,Prod.ext_iff] at h
  by_cases h₁ : b.1 < x
  · exact ⟨(b.1+1,b.2),by simp [Step],by dsimp; omega⟩
  by_cases h₂ : x < b.1
  · exact ⟨(b.1-1,b.2),by simp [Step],by dsimp; omega⟩
  by_cases h₃ : b.2 < y
  · exact ⟨(b.1,b.2+1),by simp [Step],by dsimp; omega⟩
  exact ⟨(b.1,b.2-1),by simp [Step],by dsimp; omega⟩

variable {S : Set Point} {a b : Point} {d k : ℤ}

/-- A walk ending within fewer than k steps of the k-th translate must
contain a pair at horizontal distance d. -/
theorem forced (hd : 0 < d) (p : Route S a b) (t : ℕ)
    (h : (b.1-(a.1+k*d)).natAbs + (b.2-a.2).natAbs ≤ t) (hk : (t : ℤ) < k) :
    Has S d := by
  induction t generalizing S b k with
  | zero =>
    have e : b = shift (k*d) a := Prod.ext (by dsimp [shift]; omega) (by dsimp [shift]; omega)
    exact divisor hd (by omega : 0 < k) (e ▸ p)
  | succ t ih =>
    by_cases e : b = (a.1+k*d,a.2)
    · exact divisor hd (by omega : 0 < k) (e ▸ p)
    obtain ⟨c,s,hc⟩ := closer b (a.1+k*d) a.2 e
    let T := {x | Route S a x}
    have sub : T ⊆ S := fun _ hx => Route.ends hx |>.2
    have pt : Route T a b := by
      clear h e s hc
      induction p with
      | start ha => exact .start (.start ha)
      | next r u hy hr => exact .next hr u (.next r u hy)
    have pc : Route (insert c T) a c :=
      (pt.mono (Set.subset_insert ..)).next s (Set.mem_insert ..)
    obtain ⟨x,hx,hy⟩ := ih pc (k := k) (by omega) (by omega)
    rcases hx with rfl | hx
    · rcases hy with he | hy
      · simp only [shift,Prod.ext_iff] at he
        omega
      · apply ih (k := k+1) hy _ (by omega)
        simp only [shift, add_mul, one_mul]
        omega
    · rcases hy with he | hy
      · apply ih (k := k-1) hx _ (by omega)
        rw [← he] at hc
        simp only [shift, sub_mul, one_mul] at *
        omega
      · exact ⟨_,sub hx,sub hy⟩

theorem lemma_2_2 {n d : ℕ} (hd : 0 < d) {k r : ℤ}
    (e : (n : ℤ) = k*d + r) (hk : |r| < k) : d ∈ A n := by
  refine ⟨hd,fun S p w => forced (by omega) w r.natAbs (k := k) ?_ ?_⟩
  · dsimp [shift]; omega
  · simpa only [Int.natCast_natAbs] using hk

def quotient (n d : ℕ) : ℕ := (n + d/2) / d

def remainder (n d : ℕ) : ℤ := (n : ℤ) - quotient n d * (d : ℤ)

theorem division (n d : ℕ) : (n : ℤ) = (quotient n d : ℤ)*d + remainder n d := by
  unfold remainder; omega

theorem centered (n : ℕ) {d : ℕ} (hd : 0 < d) :
    -(d : ℤ) ≤ 2 * remainder n d ∧ 2 * remainder n d < (d : ℤ) := by
  have h := Nat.mod_add_div (n+d/2) d
  rw [Nat.mul_comm] at h
  have := Nat.mod_lt (n+d/2) hd
  unfold remainder quotient
  rw [← Nat.cast_mul]
  omega

theorem theorem_2_5 {n d : ℕ} (hd : 0 < d) {z l} (w : Walk z l)
    {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l) {h : ℤ}
    (hx : (z j).1 - (z i).1 = (n : ℤ)) (hy : (z j).2 - (z i).2 = h)
    (hk : |remainder n d| + |h| < (quotient n d : ℤ)) :
    Has (trace z l) d := by
  apply forced (by omega) (w.route hi hj) ((remainder n d).natAbs + h.natAbs)
    (k := quotient n d)
  · have := division n d
    omega
  · simpa only [Nat.cast_add,Int.natCast_natAbs] using hk

end GaussianWalks
