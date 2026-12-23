module

public import Results.Multiplication
public import Results.Roots
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace Practical
open Nat Finset

/-- The prime called p_r in the paper. -/
def First (f : ℕ → ℕ) (r : ℕ) : Prop :=
  r.Prime ∧ AllPowers f r ∧ ∀ p : ℕ, p.Prime → p < r → ¬ AllPowers f p

/-- Only used below the first prime with unbounded exponents. -/
noncomputable def mq (f : ℕ → ℕ) (p : ℕ) := sSup {k : ℕ | Root f (p^k)}

def smaller (r : ℕ) := (range r).filter Nat.Prime

noncomputable def initial (f : ℕ → ℕ) (r : ℕ) :=
  (∏ p ∈ smaller r, p ^ mq f p) * r

def practicalValues (f : ℕ → ℕ) : Set ℕ :=
  {m | IsPractical m ∧ ∃ n : ℕ, 0 < n ∧ f n = m}

variable {a b c r p : ℕ} {f : ℕ → ℕ}

lemma exists_first (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ r, First (Q a b c) r := by
  classical
  have h := lemma_2_1 ha hb hc
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun _ hp hlt hh => Nat.find_min h hlt ⟨hp,hh⟩⟩

lemma mem_smaller : p ∈ smaller r ↔ p < r ∧ p.Prime := by simp [smaller]

lemma First.bdd (hr : First f r) (hp : p ∈ smaller r) :
    BddAbove {k : ℕ | Root f (p^k)} := by
  have hn := hr.2.2 p (mem_smaller.mp hp).2 (mem_smaller.mp hp).1
  unfold AllPowers at hn
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  refine ⟨k, ?_⟩
  rintro i ⟨n,hn,hd⟩
  by_contra! h
  exact hk ⟨n,hn,(pow_dvd_pow p h.le).trans hd⟩

lemma First.attained (hr : First f r) (hp : p ∈ smaller r) : Root f (p^mq f p) :=
  Nat.sSup_mem (s := {k : ℕ | Root f (p^k)}) ⟨0,1,by decide,by simp⟩ (hr.bdd hp)

lemma initial_pos (f : ℕ → ℕ) (hr : 0 < r) : 0 < initial f r :=
  Nat.mul_pos (prod_pos fun _ h => pow_pos (mem_smaller.mp h).2.pos _) hr

lemma initial_factors (hr : r.Prime) (hp : p.Prime) (hd : p ∣ initial f r) : p ≤ r := by
  by_contra! h
  rcases hp.dvd_mul.mp hd with hd|hd
  · have co : p.Coprime (∏ x ∈ smaller r, x ^ mq f x) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro x hx
      exact ((coprime_primes hp (mem_smaller.mp hx).2).mpr
        ((mem_smaller.mp hx).1.trans h).ne').pow_right _
    exact hp.coprime_iff_not_dvd.mp co hd
  · exact h.not_ge (le_of_dvd hr.pos hd)

/-- The obstruction in Theorem 2.3. All prime powers below the cut
divide the corresponding part of the test number. -/
theorem necessary (hr : First f r) (hi : (practicalValues f).Infinite) :
    IsPractical (initial f r) := by
  obtain ⟨m,⟨hm,n,hn,he⟩,hlt⟩ := Set.infinite_iff_exists_gt.mp hi r
  have hpos := initial_pos f hr.1.pos
  apply (stewart_sierpinski hpos).mpr
  intro p hp hd
  have hpr := initial_factors hr.1 hp hd
  apply (hm.cut (hpr.trans hlt.le)).trans
  apply Nat.add_le_add_right
  apply sigma_mono (prior_pos _ _)
  apply dvd_prior hpos _ (fun _ hq hdq => prior_lt_prime hq hdq)
  apply (factorization_prime_le_iff_dvd (prior_pos m p).ne' hpos.ne').mp
  intro q hq
  rw [prior_factors]
  split
  next h =>
    have hmem := mem_smaller.mpr ⟨h.trans_le hpr,hq⟩
    have hle : m.factorization q ≤ mq f q :=
      le_csSup (hr.bdd hmem) (show Root f (q ^ m.factorization q) from
        ⟨n,hn,he.symm ▸ (hq.pow_dvd_iff_le_factorization hm.1.ne').mpr le_rfl⟩)
    apply (hq.pow_dvd_iff_le_factorization hpos.ne').mp
    exact (pow_dvd_pow q hle).trans ((dvd_prod_of_mem (fun x => x ^ mq f x) hmem).trans
      (dvd_mul_right ..))
  next => exact Nat.zero_le _

end Practical
