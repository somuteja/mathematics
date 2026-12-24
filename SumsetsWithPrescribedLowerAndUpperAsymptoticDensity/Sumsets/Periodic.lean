import Sumsets.Blocks

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

def residues (p q : ℕ) : Set ℕ := {x | x % q < p}

theorem periodic {p q : ℕ} (hp : p ≤ q) (hq : 0 < q) (n : ℕ) :
    |C (residues p q) n - (p : ℝ) / q * n| ≤ q := by
  let S := residues p q
  have hq' : (0:ℝ) < q := by positivity
  have he : C S q = p := by
    rw [card_C, show (range q).filter (· ∈ S) = range p by
      ext x
      simp only [mem_filter,mem_range,S,residues,Set.mem_ofPred_eq]
      by_cases h : x < q
      · rw [Nat.mod_eq_of_lt h]; omega
      omega, card_range]
  have hadd (m : ℕ) : C S (q+m) = p + C S m := by
    unfold C at *
    rw [sum_range_add, he]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [S,residues,add_comm q i,Nat.add_mod_right]
  have hm (t r : ℕ) : C S (q*t+r) = (p:ℝ)*t + C S r := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, add_comm (q*t),add_assoc,hadd,ih,Nat.cast_succ]; ring
  let r := n%q
  let t := n/q
  have e : n = q*t+r := by rw [add_comm]; exact (Nat.mod_add_div _ _).symm
  have er : (r:ℝ) < q := Nat.cast_lt.mpr (Nat.mod_lt n hq)
  have hd : (p:ℝ)/q ≤ 1 := (div_le_one hq').mpr (by exact_mod_cast hp)
  change |C S n - _| ≤ _
  rw [e,hm,Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc,div_mul_cancel₀ _ hq'.ne',abs_le]
  constructor <;> linarith [(bounds S r).1,(bounds S r).2,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) r),show (0:ℝ) ≤ p/(q:ℝ)*r by positivity]

/-- At most M points at each edge may be exceptional. -/
theorem trim {S T : Set ℕ} {l r M n : ℕ} (hl : l ≤ n) (hr : n ≤ r)
    (h : ∀ x, l+M ≤ x → x+M < r → x ∈ S → x ∈ T) :
    C S n - C S l ≤ C T n - C T l + 2*M := by
  by_cases ht : l + M + M ≤ n
  · have h₁ := segment (S:=S) (T:=T) (show l+M ≤ n-M by omega)
      (fun x hx hy => h x hx (by omega))
    have h₂ := step S (show l ≤ l+M by omega)
    have h₃ := step S (show n-M ≤ n by omega)
    rw [Nat.cast_add] at h₂
    rw [Nat.cast_sub (by omega : M ≤ n)] at h₃
    linarith [h₂.2,h₃.2,(step T (show l ≤ l+M by omega)).1,(step T (show n-M ≤ n by omega)).1]
  have he : (n:ℝ) ≤ l + (M:ℝ) + M := by exact_mod_cast (show n ≤ l+M+M by omega)
  linarith [(step S hl).2,(step T hl).1]

theorem flow_of {S : Set ℕ} {L R : ℕ → ℕ} {p q M : ℕ} (hp : p ≤ q) (hq : 0 < q)
    (ht : Tendsto L atTop atTop)
    (h : ∀ᶠ i in atTop, L i ≤ R i ∧ R i ≤ L (i+1) ∧
      (∀ x, L i + M ≤ x → x+M < R i → (x ∈ S ↔ x % q < p)) ∧
      ∀ x, R i + M ≤ x → x+M < L (i+1) → x ∉ S) :
    Flow S L R ((p:ℝ)/q) (2*M + 2*(q:ℝ)) := by
  refine ⟨ht,by positivity,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨l,r,u,v⟩ := hi
  refine ⟨l,r,?_,?_⟩
  · intro n hn hn'
    have h1 := trim (S:=S) (T:=residues p q) (M:=M) hn hn' (fun x a b => (u x a b).mp)
    have h2 := trim (T:=S) (S:=residues p q) (M:=M) hn hn' (fun x a b => (u x a b).mpr)
    obtain ⟨a,b⟩ := abs_le.mp (periodic hp hq n)
    obtain ⟨c,d⟩ := abs_le.mp (periodic hp hq (L i))
    rw [abs_le]; constructor <;> linarith
  · have he := trim (S:=S) (T:=∅) (M:=M) r le_rfl (fun x a b hx => (v x a b hx).elim)
    simp only [show ∀ n, C ∅ n = 0 by simp [C]] at he
    linarith [Nat.cast_nonneg (α:=ℝ) q]

end Sumsets
