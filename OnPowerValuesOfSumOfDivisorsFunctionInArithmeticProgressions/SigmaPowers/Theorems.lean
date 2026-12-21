module

public import SigmaPowers.Products
public import SigmaPowers.Primes
public import Mathlib.Data.Nat.Squarefree

/-!
# On power values of sum of divisors function in arithmetic progressions

Sai Teja Somu and Vidyanshu Mishra, arXiv:2201.06939v2.
The conclusions below use positive indices, including when the offset is zero.
-/

@[expose] public section
open Finset Filter
namespace SigmaPowers

variable {a b k : ℕ}

/-- Lemma 4, with the extra conclusions of squarefreeness and n > x/2.
Every selected prime belongs to the requested class. -/
theorem lemma4 (ha : 0 < a) (hab : a.Coprime b) (hk : 2 ≤ k)
    (hord : (orderOf (b : ZMod a)).Coprime k) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, 0 < n ∧ x/2 < n ∧ Squarefree n ∧
      n ≡ b [MOD a] ∧ SigmaPower k n ∧
      ∀ p ∈ n.primeFactors, x/2 < p ∧ (p : ℝ) ≤ x ∧ p ≡ b [MOD a] := by
  have ht : 0 < orderOf (b : ZMod a) := by
    apply IsOfFinOrder.orderOf_pos
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨a.totient, Nat.totient_pos.mpr ha, ?_⟩
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hab.symm)
  obtain ⟨C,hC⟩ := power_selection (by omega : 0 < k) ht hord.symm
  filter_upwards [prime_supply ha hab.symm C] with x hx
  obtain ⟨P,S,hsize,_,hP⟩ := hx
  obtain ⟨u,hu,⟨q,hq⟩,hl,y,hy,he⟩ := hC P S (fun p => p+1)
    (fun p hp => ⟨Nat.succ_pos _, (hP p hp).2.2.2.2⟩) hsize
  have hp (p) (h : p ∈ u) := hP p (hu h)
  have hprime (p) (h : p ∈ u) := (hp p h).1
  let n := ∏ p ∈ u, p
  have hn : 0 < n := prod_pos fun p h => (hprime p h).pos
  have hf : n.primeFactors = u := Nat.primeFactors_prod hprime
  refine ⟨n,hn, (hp q hq).2.1.trans_le (Nat.cast_le.mpr
    (Nat.le_of_dvd hn (dvd_prod_of_mem (fun p => p) hq))), ?_,
    prod_congruent (fun p h => (hp p h).2.2.2.1) hl,
    ⟨y,hy,(sigma_prod hprime).trans he⟩, ?_⟩
  · simpa only [hf] using Nat.squarefree_prod_primeFactors n
  · rw [hf]
    exact fun p h => ⟨(hp p h).2.1,(hp p h).2.2.1,(hp p h).2.2.2.1⟩

/-- Theorem 1. The stronger version also allows offset zero when coprimality permits it. -/
theorem theorem1 (ha : 0 < a) (hab : a.Coprime b) (hk : 2 ≤ k)
    (hord : (orderOf (b : ZMod a)).Coprime k) :
    {n : ℕ | 0 < n ∧ n ≡ b [MOD a] ∧ SigmaPower k n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨x,hx,n,hn,hl,_,he,hp,_⟩ :=
    ((eventually_ge_atTop (2 * (B : ℝ))).and (lemma4 ha hab hk hord)).exists
  exact ⟨n,⟨hn,he,hp⟩,Nat.cast_lt.mp (by linarith : (B : ℝ) < n)⟩

/-- Corollary 1. -/
theorem corollary1 (ha : 0 < a) (hk : 2 ≤ k) :
    {n : ℕ | 0 < n ∧ n ≡ 1 [MOD a] ∧ SigmaPower k n}.Infinite :=
  theorem1 ha (Nat.coprime_one_right a) hk (by simp)

/-- Pass from a residue class to the progression with positive indices. -/
theorem progression (ha : 0 < a)
    (h : {m : ℕ | 0 < m ∧ m ≡ b [MOD a] ∧ SigmaPower k m}.Infinite) :
    {n : ℕ | 0 < n ∧ SigmaPower k (a*n+b)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m,⟨_,he,hp⟩,hm⟩ := h.exists_gt (a*B+b)
  have hbm : b ≤ m := by omega
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' hbm).mp he.symm
  have hmn : m = a*n+b := by omega
  have hbn : B < n := (Nat.mul_lt_mul_left ha).mp (by omega)
  exact ⟨n,⟨by omega, hmn ▸ hp⟩,hbn⟩

theorem theorem1_progression (ha : 0 < a) (hab : a.Coprime b) (hk : 2 ≤ k)
    (hord : (orderOf (b : ZMod a)).Coprime k) :
    {n : ℕ | 0 < n ∧ SigmaPower k (a*n+b)}.Infinite :=
  progression ha (theorem1 ha hab hk hord)

/-- One witness suffices even when a and b have a common factor.
Use Corollary 1 modulo a*m so that every multiplier is coprime to the seed m. -/
theorem infinite_of_one (ha : 0 < a) (hk : 2 ≤ k)
    {m : ℕ} (hm : 0 < m) (he : m ≡ b [MOD a]) (hp : SigmaPower k m) :
    {n : ℕ | 0 < n ∧ SigmaPower k (a*n+b)}.Infinite := by
  apply progression ha
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨r,⟨hr,hr1,hrp⟩,hBr⟩ := (corollary1 (Nat.mul_pos ha hm) hk).exists_gt B
  have hcop : r.Coprime m :=
    (hr1.of_dvd (dvd_mul_left m a)).gcd_eq.trans (Nat.coprime_one_left m)
  have he' := (hr1.of_dvd (dvd_mul_right a m)).mul_left m
  rw [mul_one] at he'
  exact ⟨m*r, ⟨Nat.mul_pos hm hr, he'.trans he, hp.mul hrp hcop.symm⟩,
    hBr.trans_le (Nat.le_mul_of_pos_left r hm)⟩

/-- Theorem 2. No restrictions on the offset b or its common factors with a. -/
theorem theorem2 (ha : 0 < a) (b : ℕ) (hk : 2 ≤ k) :
    (∀ n : ℕ, 0 < n → ¬ SigmaPower k (a*n+b)) ∨
      {n : ℕ | 0 < n ∧ SigmaPower k (a*n+b)}.Infinite := by
  by_cases h : ∃ n : ℕ, 0 < n ∧ SigmaPower k (a*n+b)
  · obtain ⟨n,hn,hp⟩ := h
    exact Or.inr (infinite_of_one ha hk (by positivity : 0 < a*n+b)
      (by simp [Nat.ModEq, Nat.add_mod]) hp)
  · exact Or.inl fun n hn hp => h ⟨n,hn,hp⟩

end SigmaPowers
