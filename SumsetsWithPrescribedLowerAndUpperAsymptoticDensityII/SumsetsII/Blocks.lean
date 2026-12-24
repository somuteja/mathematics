import SumsetsII.Periodic

/-! Lemma 2.1, inclusions (1) and (2), with the actual residue set.
Here t = p−1. The first block is indexed by 1. -/
noncomputable section
open Filter Topology Sumsets
open scoped Classical Pointwise
namespace SumsetsII

def pattern (w : ℕ) (B : Set ℕ) : Set ℕ := Set.Iic w + B

variable {α β : ℝ} {q t k h : ℕ} {B : Set ℕ}

/-- Group a representation by the largest index of its summands.
This is the maximum-index induction of Part I, starting at 1. -/
theorem largest_index (ha : 1 < α) (hb : 0 < β) (t q k : ℕ) (hk : 1 ≤ k) :
    k • blocks α β (t+1) q 1 ⊆ blocks α (k*β) (k*t+1) q 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [succ_nsmul]
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨⟨i,hi,li,ui⟩,ry⟩ := ih hy
    obtain ⟨⟨j,_,lj,uj⟩,rz⟩ := hz
    refine ⟨⟨max i j,hi.trans (le_max_left _ _),?_,?_⟩,?_⟩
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

/-- (1). No modular wraparound is possible. -/
theorem outer_bound (ha : 1 < α) (hb : 0 < β) (hk : 1 ≤ k) (hq : k*t+h+1 ≤ q)
    (hn : Normal B h) :
    k • blocks α β (t+1) q 1 + B ⊆ model α (k*β) q h (pattern (k*t) B) := by
  intro x hx
  obtain ⟨y,hy,b,hb',rfl⟩ := Set.mem_add.mp hx
  obtain ⟨⟨i,hi,hl,hr⟩,hm⟩ := largest_index ha hb t q k hk hy
  obtain ⟨l,r⟩ := (mem_block (by linarith : 0 < α) (by positivity : 0 < k*β)).mp ⟨hl,hr⟩
  have le := hn.bound hb'
  refine ⟨⟨i,hi,by omega,by omega⟩,?_⟩
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : b < q),
    Nat.mod_eq_of_lt (by omega : y%q+b < q)]
  exact Set.mem_add.mpr ⟨_,show y%q ≤ k*t by omega,_,hb',rfl⟩

/-- The complete periods from Part I eventually lie beyond block zero. -/
theorem periods (ha : 1 < α) (hb : 2 < β) (ht : t < q) :
    ∀ᶠ i in atTop, ∃ l r : ℕ, 2*l ≤ r ∧ left α i ≤ q*l ∧ q*l ≤ left α i + q ∧
      right α β i ≤ q*r + 2*q ∧ box q l r t ⊆ blocks α β (t+1) q 1 := by
  filter_upwards [full_periods ha hb ht,(left_top ha).eventually
    (eventually_gt_atTop ⌊β⌋₊)] with i hi hi'
  obtain ⟨l,r,h₁,h₂,h₃,h₄,sub⟩ := hi
  refine ⟨l,r,h₁,h₂,h₃,h₄,fun x hx => ?_⟩
  obtain ⟨⟨j,_,hl,hr⟩,hm⟩ := sub hx
  refine ⟨⟨j,?_,hl,hr⟩,hm⟩
  obtain ⟨y,z,hy,_,_,rfl⟩ := hx
  cases j with
  | zero =>
    rw [pow_zero,mul_one] at hr
    have := Nat.le_floor hr
    have := Nat.mul_le_mul_left q hy
    omega
  | succ => omega

/-- (2). Use i copies of a large block and k−i copies of a fixed complete
period. The quotient intervals overlap by Sumsets.cover. Every allowed
residue splits as z + b with z ≤ k*t and b ∈ B. -/
theorem inner_bound (ha : 1 < α) (hb : 2 < β) (hk : 1 ≤ k) (ht : t < q) (B : Set ℕ) :
    ∃ M : ℕ, ∀ᶠ i in atTop, ∀ x, left α i + M ≤ x → x+M < right α (k*β) i →
      x % q ∈ pattern (k*t) B → x ∈ k • blocks α β (t+1) q 1 + B := by
  have hq : 0 < q := by omega
  have H := periods ha hb ht
  obtain ⟨_,s,r₀,hs,_,_,_,hs'⟩ := H.exists
  have anchor : box q s s t ⊆ blocks α β (t+1) q 1 := by
    rintro x ⟨y,z,u,v,w,e⟩
    exact hs' ⟨y,z,u,by omega,w,e⟩
  let M := 2*q + q*((k-1)*s) + 2*k*q + k
  refine ⟨M,?_⟩
  filter_upwards [H,(left_top ha).eventually (eventually_ge_atTop (q*s))] with i hi hsi
  obtain ⟨l,r,hlr,hl,hl',hr,sub⟩ := hi
  intro x hx hy hu
  obtain ⟨z,hz,b,hb',he⟩ := Set.mem_add.mp hu
  have e := Nat.mod_add_div x q
  refine Set.mem_add.mpr ⟨q*(x/q)+z,?_,b,hb',by omega⟩
  apply cover hlr (Nat.le_of_mul_le_mul_left (hsi.trans hl) hq) anchor sub hk
  have hmod := Nat.mod_lt x hq
  have hr' : right α (k*β) i ≤ k * right α β i := by
    have h : β*α^i < (right α β i : ℝ) := by
      unfold right; rw [Nat.cast_succ]; exact Nat.lt_floor_add_one _
    have h' := mul_lt_mul_of_pos_left h (show (0:ℝ) < k by positivity)
    rw [← mul_assoc,← Nat.cast_mul] at h'
    have hα : 0 < α := by linarith
    have hβ : 0 < β := by linarith
    exact (Nat.floor_lt (by positivity)).mpr h'
  refine ⟨x/q,z,?_,?_,hz,rfl⟩
  · apply Nat.le_of_mul_le_mul_left _ hq
    rw [mul_add]
    unfold M at hx
    omega
  · apply Nat.le_of_mul_le_mul_left _ hq
    have hkr := Nat.mul_le_mul_left k hr
    rw [mul_add,mul_left_comm k q,← mul_assoc k 2,mul_comm k 2] at hkr
    unfold M at hy
    omega

/-- Exact formula under the original numerical assumptions after normalization.
The multiplier is the number of distinct residues, even when there are holes. -/
theorem block_formula (hk : 2 ≤ k) (hq : k*t+h+1 ≤ q)
    (hb : 2 < β) (ha : k*β < α) (hn : Normal B h) :
    Pair (k • blocks α β (t+1) q 1 + B)
      ((k*β-1)*width (pattern (k*t) B) q/((α-1)*q))
      (α*(k*β-1)*width (pattern (k*t) B) q/((α-1)*(k*β)*q)) := by
  have hk' : 1 ≤ k := by omega
  have hg : 1 < k*β := by nlinarith [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have ht : t < q := by have := Nat.le_mul_of_pos_left t hk'; omega
  obtain ⟨M,hm⟩ := inner_bound (hg.trans ha) hb hk' ht B
  exact remove_exceptions (outer_bound (hg.trans ha) (by linarith) hk' hq hn)
    (model_pair ha hg (by omega) h _) (exceptions_zero ha hg hm)

end SumsetsII
