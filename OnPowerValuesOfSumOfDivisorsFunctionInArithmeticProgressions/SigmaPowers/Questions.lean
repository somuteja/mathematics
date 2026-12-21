module

public import SigmaPowers.Theorems
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Sqrt

/-!
# Section 3

The questions are propositions. The two implications in the text are theorems.
The counting function uses n ≡ b modulo a as in the questions and Table 1.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace SigmaPowers

def solutions (X a b k : ℕ) :=
  (Icc 1 X).filter fun n => n ≡ b [MOD a] ∧ SigmaPower k n

def N (x : ℝ) (a b k : ℕ) := (solutions ⌊x⌋₊ a b k).card

def ratio (a b₁ b₂ k : ℕ) (x : ℝ) : ℝ≥0∞ :=
  (N x a b₁ k : ℝ≥0∞) / (N x a b₂ k : ℝ≥0∞)

def Q1 : Prop :=
  ∃ a b k : ℕ, 0 < a ∧ 2 ≤ k ∧ ∀ n : ℕ, 0 < n → ¬ SigmaPower k (a*n+b)

def Q2 : Prop :=
  ∀ a b₁ b₂ k : ℕ, b₁ < a → b₂ < a → 2 ≤ k →
    (∃ x : ℝ, 0 < N x a b₁ k ∧ 0 < N x a b₂ k) →
    0 < liminf (ratio a b₁ b₂ k) atTop

def Q3 : Prop :=
  ∀ a b₁ b₂ k : ℕ, b₁ < a → b₂ < a → 2 ≤ k →
    (∃ x : ℝ, 0 < N x a b₁ k ∧ 0 < N x a b₂ k) ∧
    Tendsto (ratio a b₁ b₂ k) atTop (𝓝 1)

def Q4 : Prop := 1 < limsup (ratio 7 0 1 2) atTop

/-- Require a nonzero polynomial so that σ is evaluated at positive integers. -/
def Q5 : Prop :=
  ∀ p : Polynomial ℕ, p ≠ 0 → ∀ k : ℕ, 2 ≤ k →
    {n : ℕ | 0 < n ∧ SigmaPower k (p.eval n)}.Infinite

theorem all_progressions_of_not_Q1 (h : ¬ Q1) {a k : ℕ} (ha : 0 < a) (b : ℕ) (hk : 2 ≤ k) :
    {n : ℕ | 0 < n ∧ SigmaPower k (a*n+b)}.Infinite :=
  (theorem2 ha b hk).resolve_left fun hn => h ⟨a,b,k,ha,hk,hn⟩

theorem not_Q3_of_Q4 (h : Q4) : ¬ Q3 := by
  intro h3
  have he := (h3 7 0 1 2 (by decide) (by decide) (by decide)).2.limsup_eq
  exact h.ne he.symm

private def testSquares (b X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => n % 7 = b % 7 ∧
    0 < (∑ d ∈ n.divisors, d).sqrt ∧
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.divisors, d).sqrt ^ 2

private theorem squares_eq (b X : ℕ) : solutions X 7 b 2 = testSquares b X := by
  ext n
  rw [solutions, testSquares, mem_filter, mem_filter]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨y,hy,he⟩
    rw [he,Nat.sqrt_eq']
    exact ⟨hy,rfl⟩
  · exact fun h => ⟨_,h.1,h.2⟩

/- The first cutoff of Table 1, with n starting at 1. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem table_first_row : solutions 100 7 0 2 = {70} ∧ solutions 100 7 1 2 = {1,22} := by
  rw [squares_eq,squares_eq]
  decide +kernel

end SigmaPowers
