module

public import SigmaPowers.Selection
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PowModTotient

/-!
# From subset sums to positive perfect powers

The arithmetic function is the ordinary sum of all positive divisors.
We select indices, so we can apply the result directly to the weights p+1.
-/

@[expose] public section
open Finset ArithmeticFunction
namespace SigmaPowers

/-- The sum of divisors of n is a positive kth power. -/
def SigmaPower (k n : ℕ) : Prop :=
  ∃ y : ℕ, 0 < y ∧ ∑ d ∈ n.divisors, d = y ^ k

theorem SigmaPower.mul {k m n : ℕ} (hm : SigmaPower k m) (hn : SigmaPower k n)
    (h : m.Coprime n) : SigmaPower k (m*n) := by
  obtain ⟨x,hx,he⟩ := hm
  obtain ⟨y,hy,hf⟩ := hn
  refine ⟨x*y, Nat.mul_pos hx hy, ?_⟩
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime h, sigma_one_apply,
    sigma_one_apply, he, hf, mul_pow]

/-- Valuation vectors modulo k, restricted to the finite prime support S. -/
def coordinates (k : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) (i : ℕ) (p : S) : ZMod k :=
  (w i).factorization p

theorem power_of_zero_sum {k : ℕ} {A S u : Finset ℕ} {w : ℕ → ℕ}
    (hw : ∀ i ∈ A, 0 < w i ∧ (w i).primeFactors ⊆ S)
    (hu : u ⊆ A) (hz : ∑ i ∈ u, coordinates k S w i = 0) :
    ∃ y : ℕ, 0 < y ∧ ∏ i ∈ u, w i = y ^ k := by
  let N := ∏ i ∈ u, w i
  have hpos : 0 < N := prod_pos fun i hi => (hw i (hu hi)).1
  have hdiv (p) (hp : p ∈ N.primeFactors) : k ∣ N.factorization p := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i,hi,hpi⟩ := ((Nat.prime_iff.mp hpr).dvd_finsetProd_iff w).mp hd
    have hwi := hw i (hu hi)
    have hps := hwi.2 (Nat.mem_primeFactors.mpr ⟨hpr,hpi,hwi.1.ne'⟩)
    have hz' := congrFun hz ⟨p,hps⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.factorization_prod_apply
      (fun j hj => (hw j (hu hj)).1.ne'), Nat.cast_sum]
    simpa only [Finset.sum_apply, Pi.zero_apply, coordinates] using hz'
  refine ⟨∏ p ∈ N.primeFactors, p ^ (N.factorization p / k),
    prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _), ?_⟩
  rw [← prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hpos.ne').trans (prod_congr rfl fun p hp => ?_)
  rw [← pow_mul, mul_comm _ k, Nat.mul_div_cancel' (hdiv p hp)]

/-- A variant of Lemma 3 with a linear bound, for fixed k and t. -/
theorem power_selection {k t : ℕ} (hk : 0 < k) (ht : 0 < t) (hkt : k.Coprime t) :
    ∃ C : ℕ, ∀ (A S : Finset ℕ) (w : ℕ → ℕ),
      (∀ i ∈ A, 0 < w i ∧ (w i).primeFactors ⊆ S) →
      C * (S.card + 1) ≤ A.card →
      ∃ u ⊆ A, u.Nonempty ∧ u.card ≡ 1 [MOD t] ∧
        ∃ y : ℕ, 0 < y ∧ ∏ i ∈ u, w i = y ^ k := by
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero t := ⟨ht.ne'⟩
  obtain ⟨C,hC⟩ := selection hk hkt
  refine ⟨C, ?_⟩
  intro A S w hw hA
  let f := coordinates k S w
  have hf (i : ℕ) : k • f i = 0 := by
    funext p
    simp [Pi.smul_apply, nsmul_eq_mul]
  obtain ⟨u,hu,hne,hz,hl⟩ := hC (S → ZMod k) S.card
    (by simp [ZMod.card]) ℕ A f hf hA
  exact ⟨u,hu,hne,hl,power_of_zero_sum hw hu hz⟩

theorem sigma_prod {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime) :
    ∑ d ∈ (∏ p ∈ u, p).divisors, d = ∏ p ∈ u, (p+1) := by
  rw [← sigma_one_apply, isMultiplicative_sigma.map_prod (fun p => p) u]
  · apply prod_congr rfl
    intro p hp
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) (hu p hp)
  · exact fun p hp q hq hpq => (Nat.coprime_primes (hu p hp) (hu q hq)).mpr hpq

theorem prod_congruent {a b : ℕ} {u : Finset ℕ} (hu : ∀ p ∈ u, p ≡ b [MOD a])
    (hl : u.card ≡ 1 [MOD orderOf (b : ZMod a)]) : (∏ p ∈ u, p) ≡ b [MOD a] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_prod]
  calc
    _ = ∏ _p ∈ u, (b : ZMod a) :=
      prod_congr rfl fun p hp => (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hu p hp)
    _ = _ := by rw [prod_const, pow_eq_pow_of_modEq hl (pow_orderOf_eq_one _), pow_one]

end SigmaPowers
