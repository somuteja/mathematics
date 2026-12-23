module

public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Nat Finset
namespace Practical

/-- The product of the full prime powers in n for primes strictly below p. -/
def prior (n p : ℕ) : ℕ :=
  (n.factorization.filter (· < p)).prod (· ^ ·)

def sigma (n : ℕ) := ∑ d ∈ n.divisors, d

def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → ∃ s ⊆ n.divisors, ∑ d ∈ s, d = r

variable {m n p q : ℕ}

theorem prior_eq_prod (n p : ℕ) :
    prior n p = ∏ q ∈ n.primeFactors with q < p, q ^ n.factorization q := by
  rw [prior, Finsupp.prod, Finsupp.support_filter, support_factorization]
  apply prod_congr rfl
  intro q hq
  rw [Finsupp.filter_apply_pos (· < p) _ (mem_filter.mp hq).2]

lemma prior_pos (n p : ℕ) : 0 < prior n p := by
  apply Nat.pos_of_ne_zero
  apply Finsupp.prod_ne_zero_iff.mpr
  intro i hi
  rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
  have hi0 : n.factorization i ≠ 0 := by split at hi <;> simp_all
  have h : i ∈ n.primeFactors := Finsupp.mem_support_iff.mpr hi0
  exact pow_ne_zero _ (prime_of_mem_primeFactors h).ne_zero

lemma prior_factors (n p q : ℕ) :
    (prior n p).factorization q = if q < p then n.factorization q else 0 := by
  unfold prior
  rw [factorization_prod_pow_eq_self_of_le_factorization (n := n), Finsupp.filter_apply]
  intro x
  simp only [Finsupp.filter_apply]
  split <;> omega

lemma prior_dvd (hn : 0 < n) (p : ℕ) : prior n p ∣ n := by
  apply (factorization_le_iff_dvd (prior_pos n p).ne' hn.ne').mp
  intro q
  rw [prior_factors]
  split <;> simp

lemma prior_lt_prime (hq : q.Prime) (hd : q ∣ prior n p) : q < p := by
  have h : (prior n p).factorization q ≠ 0 :=
    Finsupp.mem_support_iff.mp (mem_primeFactors.mpr ⟨hq, hd, (prior_pos n p).ne'⟩)
  by_contra! h'
  simp [prior_factors, h'.not_gt] at h

lemma dvd_prior (hn : 0 < n) (hd : m ∣ n)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → q < p) : m ∣ prior n p := by
  have hm := ne_zero_of_dvd_ne_zero hn.ne' hd
  apply (factorization_prime_le_iff_dvd hm (prior_pos n p).ne').mp
  intro q hq
  rw [prior_factors]
  by_cases hdq : q ∣ m
  · rw [ite_eq_left (h q hq hdq)]
    exact (factorization_le_iff_dvd hm hn.ne').mpr hd q
  · simp [factorization_eq_zero_of_not_dvd hdq]

lemma prior_prior (n : ℕ) (h : q ≤ p) : prior (prior n p) q = prior n q := by
  apply factorization_inj (prior_pos _ _).ne' (prior_pos _ _).ne'
  ext x
  simp only [prior_factors]
  split <;> first | rfl | (split <;> first | rfl | omega)

/-- Strip the largest prime power. -/
lemma split_max (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ a : ℕ, n = prior n p * p ^ (a + 1) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hs : n.primeFactors.Nonempty := ⟨q, mem_primeFactors.mpr ⟨hq,hqn,hn0⟩⟩
  let p := n.primeFactors.max' hs
  have hmem : p ∈ n.primeFactors := max'_mem _ _
  obtain ⟨hp,hd,_⟩ := mem_primeFactors.mp hmem
  have he : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
  refine ⟨p,hp,hd,n.factorization p - 1,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n.factorization p)]
  apply factorization_inj hn0 (mul_ne_zero (prior_pos _ _).ne' (pow_ne_zero _ hp.ne_zero))
  rw [factorization_mul (prior_pos _ _).ne' (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  ext x
  rw [Finsupp.add_apply, prior_factors, Finsupp.single_apply]
  rcases lt_trichotomy x p with h|h|h
  · simp [h,h.ne']
  · simp [h]
  · have hx : n.factorization x = 0 := by
      by_contra hne
      exact h.not_ge (le_max' _ _ (show x ∈ n.primeFactors from Finsupp.mem_support_iff.mpr hne))
    simp [hx,h.ne,h.not_gt]

lemma prior_smaller (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) : prior n p < n :=
  lt_of_le_of_ne (le_of_dvd hn (prior_dvd hn p)) fun e =>
    (lt_irrefl p) (prior_lt_prime hp (e.symm ▸ hd : p ∣ prior n p))

/-- An ordering encoded by successive insertions, starting at 1.
Each insertion records freshness and the bound using precisely the earlier terms. -/
inductive Ordered (w : ℕ → ℕ) (k : ℕ) : Finset ℕ → Prop where
  | start : Ordered w k {1}
  | step {s : Finset ℕ} {d : ℕ} : Ordered w k s → d ∉ s →
      w d ≤ s.sum w + k → Ordered w k (insert d s)

variable {w : ℕ → ℕ} {k a : ℕ} {s t : Finset ℕ}

lemma Ordered.one_mem (h : Ordered w k s) : 1 ∈ s := by
  induction h with
  | start => simp
  | step _ _ _ ih => exact mem_insert_of_mem ih

lemma mul_inj (ha : 0 < a) : Function.Injective (a * ·) :=
  fun _ _ e => Nat.mul_left_cancel ha e

/-- A new layer consists of the divisors having the new maximum p-exponent. -/
lemma layer (hm : 0 < m) (hp : p.Prime) (v : ℕ) :
    (m * p ^ (v+1)).divisors =
    (m * p ^ v).divisors ∪ m.divisors.image (p ^ (v+1) * ·) := by
  have hp0 := hp.pos
  ext d
  simp only [mem_union, mem_image, mem_divisors, ne_eq, mul_eq_zero, pow_eq_zero_iff',
    hm.ne', hp.ne_zero, false_and, or_self, not_false_eq_true, and_true]
  constructor
  · intro hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
    rcases hi.eq_or_lt with rfl|hlt
    · exact Or.inr ⟨x,hx,mul_comm _ _⟩
    · exact Or.inl (mul_dvd_mul hx (pow_dvd_pow _ (by omega)))
  · rintro (hd|⟨x,hx,rfl⟩)
    · exact hd.trans (mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega)))
    · rw [mul_comm]
      exact mul_dvd_mul hx (dvd_refl _)

lemma layer_disjoint (hp : p.Prime) (hc : ¬p ∣ m) (v : ℕ) :
    Disjoint (m * p ^ v).divisors (m.divisors.image (p ^ (v+1) * ·)) := by
  rw [disjoint_left]
  intro d hd h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  have he := (dvd_mul_right _ x).trans (dvd_of_mem_divisors hd)
  rw [pow_succ, mul_comm m] at he
  exact hc (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) he)

lemma layer_sum (ha : 0 < a) (hd : Disjoint t (s.image (a * ·)))
    (hw : ∀ d ∈ s, w (a*d) = w a * w d) :
    (t ∪ s.image (a * ·)).sum w = t.sum w + w a * s.sum w := by
  rw [sum_union hd, sum_image (mul_inj ha).injOn, Finset.mul_sum]
  exact congrArg (t.sum w + ·) (sum_congr rfl hw)

lemma Ordered.extend (ht : Ordered w k t) (hs : Ordered w k s) (ha : 0 < a)
    (hd : Disjoint t (s.image (a * ·))) (hw : ∀ d ∈ s, w (a*d) = w a * w d)
    (hb : w a ≤ t.sum w + k) (hk : k ≤ 1) :
    Ordered w k (t ∪ s.image (a * ·)) := by
  induction hs with
  | start =>
    simp only [image_singleton, mul_one, union_singleton]
    exact ht.step (by simpa using hd) hb
  | @step s d _ hf hle ih =>
    rw [image_insert, union_insert]
    rw [image_insert, disjoint_insert_right] at hd
    have hw' : ∀ x ∈ s, w (a*x) = w a * w x :=
      fun x hx => hw x (mem_insert_of_mem hx)
    apply (ih hd.2 hw').step
    · simp [hd.1, mem_image, (mul_inj ha).eq_iff, hf]
    · rw [hw d (mem_insert_self ..), layer_sum ha hd.2 hw']
      have h := Nat.mul_le_mul_left (w a) hle
      rw [mul_add] at h
      have := Nat.mul_le_mul_left (w a) hk
      omega

lemma sigma_ge (hn : 0 < n) : n ≤ sigma n :=
  single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (mem_divisors_self n hn.ne')

lemma Ordered.represent (h : Ordered id 1 s) (r : ℕ) (hr : r ≤ s.sum id) :
    ∃ t ⊆ s, ∑ d ∈ t, d = r := by
  induction h generalizing r with
  | start =>
    simp at hr
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl|rfl
    · exact ⟨∅,empty_subset _,by simp⟩
    · exact ⟨_,Subset.rfl,by simp⟩
  | @step s d _ hf hb ih =>
    simp only [sum_insert hf, id_eq] at hr hb
    change r ≤ d + s.sum id at hr
    by_cases hl : r ≤ s.sum id
    · obtain ⟨t,ht,he⟩ := ih r hl
      exact ⟨t,ht.trans (subset_insert ..),he⟩
    · change d ≤ s.sum id + 1 at hb
      obtain ⟨t,ht,he⟩ := ih (r-d) (by omega)
      refine ⟨insert d t,insert_subset_insert d ht,?_⟩
      rw [sum_insert (fun h => hf (ht h)),he]
      omega

lemma sigma_order_pow (hm : 0 < m) (hp : p.Prime) (hc : ¬p ∣ m)
    (hb : p ≤ sigma m + 1) (hs : Ordered id 1 m.divisors) (v : ℕ) :
    Ordered id 1 (m*p^v).divisors ∧ p^(v+1) ≤ sigma (m*p^v) + 1 := by
  induction v with
  | zero => simpa using And.intro hs hb
  | succ v ih =>
    have ha := pow_pos hp.pos (v+1)
    have hd := layer_disjoint hp hc v
    constructor
    · rw [layer hm hp v]
      exact ih.1.extend hs ha hd (fun _ _ => rfl) ih.2 (by decide)
    · have he : sigma (m*p^(v+1)) = sigma (m*p^v) + p^(v+1) * sigma m := by
        unfold sigma
        rw [layer hm hp v, layer_sum ha hd (fun _ _ => rfl)]
      rw [he,pow_succ _ (v+1)]
      have h := Nat.mul_le_mul_left (p^(v+1)) hb
      rw [mul_add,mul_one] at h
      omega

def Criterion (n : ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ≤ sigma (prior n p) + 1

lemma sigma_order (hn : 0 < n) (h : Criterion n) : Ordered id 1 n.divisors := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · rw [he,divisors_one]
      exact .start
    obtain ⟨p,hp,hd,a,e⟩ := split_max (by omega : 1 < n)
    have hs := ih _ (prior_smaller hn hp hd) (prior_pos n p) (by
      intro q hq hqd
      rw [prior_prior n (prior_lt_prime hq hqd).le]
      exact h q hq (hqd.trans (prior_dvd hn p)))
    rw [e]
    exact (sigma_order_pow (prior_pos n p) hp
      (fun d => (lt_irrefl p) (prior_lt_prime hp d)) (h p hp hd) hs (a+1)).1

/-- Stewart's obstruction at an arbitrary cut in the list of primes.
If p ≤ n we can test representability up to p, even when p does not divide n. -/
lemma IsPractical.cut (h : IsPractical n) (hp : p ≤ n) :
    p ≤ sigma (prior n p) + 1 := by
  by_contra! hlt
  obtain ⟨s,hs,he⟩ := h.2 (sigma (prior n p)+1) (by omega) (by omega)
  have hsub : s ⊆ (prior n p).divisors := by
    intro d hds
    refine mem_divisors.mpr ⟨dvd_prior h.1 (dvd_of_mem_divisors (hs hds)) ?_,(prior_pos _ _).ne'⟩
    intro q _ hqd
    have hle : d ≤ ∑ i ∈ s, i := single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hds
    exact (le_of_dvd (pos_of_mem_divisors (hs hds)) hqd).trans_lt (by omega)
  have hl : ∑ i ∈ s, i ≤ sigma (prior n p) := sum_le_sum_of_subset hsub
  omega

/-- Stewart–Sierpiński, with the empty factorization allowed. -/
theorem stewart_sierpinski (hn : 0 < n) : IsPractical n ↔ Criterion n := by
  constructor
  · exact fun h _ _ hd => h.cut (le_of_dvd hn hd)
  · exact fun h => ⟨hn,fun r _ hr => (sigma_order hn h).represent r (hr.trans (sigma_ge hn))⟩

end Practical
