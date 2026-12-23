module

public import GaussianWalks.Zigzag

@[expose] public section

namespace GaussianWalks

private theorem witness {n d : ℕ} {i j e : ℤ} (h₀ : 0 ≤ e) (h₁ : e ≤ 1)
    (hd : e < d) (hi : 0 ≤ i) (hi' : 2*i+e < d)
    (hj : 0 ≤ j) (hj' : 2*j+e ≤ d)
    (gap : right d i - left d e j = n ∨ left d e j - right d i = n) :
    d ∉ A n := by
  intro h
  have p := zigzag_route h₀ h₁ hd hi hi' hj hj'
  apply lemma_2_3 (d := d) h₀ h₁ (by omega)
  rcases gap with g|g
  · apply h.2 _ (left d e j,0)
    simpa only [shift,show left d e j + n = right d i by omega] using p
  · apply h.2 _ (right d i,0)
    simpa only [shift,show right d i + n = left d e j by omega] using p.symm

theorem avoids {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {k r : ℤ}
    (hk : 0 ≤ k) (eqn : (n : ℤ) = k*d + r)
    (hr : -(d : ℤ) ≤ 2*r) (hr' : 2*r < d) (le : k ≤ |r|) : d ∉ A n := by
  rw [abs_eq_max_neg] at le
  have hd' : 1 < d := by
    by_contra! h
    have h1 : (d : ℤ) = 1 := by omega
    rw [h1,mul_one] at eqn
    omega
  by_cases h : 0 ≤ r
  · let i := (r+k)/2
    let j := (r-k)/2
    let e := r-i-j
    have h₀ : 0 ≤ e := by unfold e i j; omega
    have h₁ : e ≤ 1 := by unfold e i j; omega
    have hij : i-j = k := by unfold i j; omega
    apply witness (n := n) h₀ h₁ (by omega) (i := i) (j := j)
      (by unfold i; omega) (by unfold e; omega) (by unfold j; omega) (by unfold e; omega)
    left
    unfold right left e
    rw [← hij] at eqn
    linarith
  · let i := (-r-k)/2
    let j := (-r+k)/2
    let e := -r-i-j
    have h₀ : 0 ≤ e := by unfold e i j; omega
    have h₁ : e ≤ 1 := by unfold e i j; omega
    have hij : j-i = k := by unfold i j; omega
    have hk' : 0 < k := by
      by_contra! h'
      rw [show k = 0 by omega,zero_mul] at eqn
      omega
    apply witness (n := n) h₀ h₁ (by omega) (i := i) (j := j)
      (by unfold i; omega) (by unfold e; omega) (by unfold j; omega) (by unfold e; omega)
    right
    unfold right left e
    rw [← hij] at eqn
    linarith

/-- The main characterization, with the negative tie convention. -/
theorem theorem_2_1 {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    d ∈ A n ↔ |remainder n d| + 1 ≤ (quotient n d : ℤ) := by
  obtain ⟨h,h'⟩ := centered n hd
  constructor
  · intro ha
    by_contra! hw
    exact avoids hn hd (by omega) (division n d) h h' (by omega) ha
  · exact fun hk => lemma_2_2 hd (division n d) (by omega)

theorem corollary_2_4 {n d : ℕ} (hd : 0 < d) (h : d^2 ≤ 2*n) : d ∈ A n := by
  have hn : 0 < n := by nlinarith
  rw [theorem_2_1 hn hd,abs_eq_max_neg]
  have h' : (d : ℤ)^2 ≤ 2*(n : ℤ) := by exact_mod_cast h
  have eqn := division n d
  obtain ⟨hr,hr'⟩ := centered n hd
  by_contra! hw
  rcases le_or_gt 0 (remainder n d) with h₁|h₁
  · nlinarith [show 2*(quotient n d : ℤ) ≤ (d : ℤ)-1 by omega]
  · nlinarith [show 2*(quotient n d : ℤ) ≤ (d : ℤ) by omega]

theorem of_dvd {n d : ℕ} (hn : 0 < n) (h : d ∣ n) : d ∈ A n := by
  obtain ⟨k,rfl⟩ := h
  have hd : 0 < d := Nat.pos_of_mul_pos_right hn
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  exact lemma_2_2 hd (k := k) (r := 0) (by push_cast; ring) (by simp [hk])

end GaussianWalks
