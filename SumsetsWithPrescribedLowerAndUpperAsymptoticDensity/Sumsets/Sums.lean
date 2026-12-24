import Sumsets.Geometric

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

def box (q l r t : ℕ) : Set ℕ := {x | ∃ y z : ℕ, l ≤ y ∧ y ≤ r ∧ z ≤ t ∧ x = q*y+z}

theorem split_interval {a b c d n : ℕ} (h : a ≤ b) (h' : c ≤ d)
    (l : a+c ≤ n) (u : n ≤ b+d) :
    ∃ x y : ℕ, a ≤ x ∧ x ≤ b ∧ c ≤ y ∧ y ≤ d ∧ n = x+y :=
  ⟨max a (n-d), n-max a (n-d), by omega,by omega,by omega,by omega,by omega⟩

theorem box_add {q l r t a b s : ℕ} (h : l ≤ r) (h' : a ≤ b) :
    box q (l+a) (r+b) (t+s) ⊆ box q l r t + box q a b s := by
  rintro _ ⟨y,z,hl,hr,hz,rfl⟩
  obtain ⟨i,j,hi,hi',hj,hj',rfl⟩ := split_interval h h' hl hr
  obtain ⟨m,n,_,hm,_,hn,rfl⟩ := split_interval (Nat.zero_le t) (Nat.zero_le s) (by omega) hz
  exact Set.mem_add.mpr ⟨_,⟨i,m,hi,hi',hm,rfl⟩,_,⟨j,n,hj,hj',hn,rfl⟩,by ring⟩

theorem box_power {q l r t k : ℕ} {A : Set ℕ} (h : l ≤ r) (sub : box q l r t ⊆ A) :
    box q (k*l) (k*r) (k*t) ⊆ k • A := by
  induction k with
  | zero =>
    simp only [zero_mul,zero_smul]
    rintro _ ⟨y,z,_,hy,hz,rfl⟩
    simp [Nat.eq_zero_of_le_zero hy,Nat.eq_zero_of_le_zero hz]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,succ_nsmul]
    exact (box_add (Nat.mul_le_mul_left k h) h).trans (Set.add_subset_add ih sub)

theorem interval_power {A : Set ℕ} {l r k : ℕ} (h : l ≤ r) (sub : Set.Icc l r ⊆ A) :
    Set.Icc (k*l) (k*r) ⊆ k • A := by
  intro x hx
  apply box_power (q:=1) (t:=0) h _ (show x ∈ box 1 (k*l) (k*r) (k*0) from
    ⟨x,0,hx.1,hx.2,by simp,by simp⟩)
  rintro _ ⟨y,z,hl,hr,hz,rfl⟩
  simpa [Nat.eq_zero_of_le_zero hz] using sub (show y ∈ Set.Icc l r from ⟨hl,hr⟩)

/-- One large block and k−1 anchor blocks, then two large blocks, and so on.
After rounding to complete periods, consecutive quotient intervals overlap. -/
theorem cover {q l r t s k : ℕ} {A : Set ℕ} (h : 2*l ≤ r) (hs : s ≤ l)
    (anchor : box q s s t ⊆ A) (large : box q l r t ⊆ A) (hk : 1 ≤ k) :
    box q (l+(k-1)*s) (k*r) (k*t) ⊆ k • A := by
  induction k, hk using Nat.le_induction with
  | base => simpa
  | succ k hk ih =>
    rw [Nat.succ_sub_one,Nat.succ_mul,Nat.succ_mul,succ_nsmul,add_comm (k • A)]
    have hl : l + (k-1)*s ≤ k*r := by
      have e : k*r = (k-1)*r + r := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
      have := Nat.mul_le_mul_left (k-1) (show s ≤ r by omega)
      omega
    rintro x ⟨y,z,hy,hy',hz,e⟩
    rw [add_comm (k*r)] at hy'
    rw [add_comm (k*t)] at hz
    by_cases hi : y ≤ r+k*s
    · apply Set.add_subset_add large (box_power le_rfl anchor (k:=k))
      exact box_add (by omega : l ≤ r) le_rfl ⟨y,z,hy,hi,hz,e⟩
    · apply Set.add_subset_add large ih
      have := Nat.mul_le_mul_right s (show k-1 ≤ k by omega)
      exact box_add (by omega : l ≤ r) hl ⟨y,z,by omega,hy',hz,e⟩

def blocks (α β : ℝ) (p q : ℕ) (start : ℕ := 0) : Set ℕ :=
  {x | (∃ i ≥ start, α^i ≤ (x:ℝ) ∧ (x:ℝ) ≤ β*α^i) ∧ x % q < p}

theorem outer {α β : ℝ} (ha : 1 < α) (hb : 0 < β) (p q k : ℕ) (hk : 1 ≤ k) :
    k • blocks α β (p+1) q 0 ⊆ blocks α (k*β) (k*p+1) q 0 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [succ_nsmul]
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨⟨i,_,li,ui⟩,ry⟩ := ih hy
    obtain ⟨⟨j,_,lj,uj⟩,rz⟩ := hz
    refine ⟨⟨max i j,Nat.zero_le _,?_,?_⟩,?_⟩
    · rw [Nat.cast_add]
      rcases le_total i j with h|h
      · rw [max_eq_right h]; exact lj.trans (le_add_of_nonneg_left (by positivity))
      · rw [max_eq_left h]; exact li.trans (le_add_of_nonneg_right (by positivity))
    · rw [Nat.cast_add,Nat.cast_succ,add_mul,one_mul,add_mul]
      exact add_le_add (ui.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ha.le (le_max_left _ _)) (by positivity)))
        (uj.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ha.le (le_max_right _ _)) hb.le))
    · rw [Nat.add_mod,Nat.succ_mul]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

end Sumsets
