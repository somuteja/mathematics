module

public import Results.Splitting
public import Results.CRT

@[expose] public section

namespace Practical
open Finset
variable {a b c r : ℕ}

/-- Clear the denominators in the tail product from Lemma 2.2. -/
lemma auxiliary_primes (ha : 0 < a) (b c r : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, r < p ∧ p.Prime ∧ Root (Q a b c) p) ∧
      (a+b+c) * (∏ p ∈ s, p) < ∏ p ∈ s, (p+1) := by
  obtain ⟨s,hs,hl⟩ := lemma_2_2 a b c (by positivity) r (a+b+c : ℕ)
  refine ⟨s,?_,?_⟩
  · intro p hp
    obtain ⟨hr,hp',n,hn,he⟩ := hs p hp
    exact ⟨hr,hp',n,hn,by unfold Q; exact_mod_cast he⟩
  · have he : (∏ p ∈ s, (1 + 1 / (p : ℝ))) =
        (∏ p ∈ s, ((p : ℝ)+1)) / ∏ p ∈ s, (p : ℝ) := by
      rw [← prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      rw [add_div, div_self (by exact_mod_cast (hs p hp).2.1.ne_zero)]
    rw [he, lt_div_iff₀ (prod_pos fun p hp => by exact_mod_cast (hs p hp).2.1.pos)] at hl
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast at hl ⊢
    exact hl

lemma practical_of_short_root {D n : ℕ} (hc : 0 < c) (hD : IsPractical D)
    (hn : n ≤ D) (hd : D ∣ Q a b c n) (hl : (a+b+c)*D ≤ sigma D) :
    IsPractical (Q a b c n) := by
  have hp := hD.1
  have hle : Q a b c n ≤ D * sigma D := by
    calc
      Q a b c n ≤ a*D^2 + b*D^2 + c*D^2 := by
        unfold Q
        have hn' : n ≤ D^2 := hn.trans (by rw [sq]; exact Nat.le_mul_of_pos_right _ hp)
        have h1 : c ≤ c * D^2 := Nat.le_mul_of_pos_right _ (by positivity)
        gcongr
      _ = D * ((a+b+c)*D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  obtain ⟨t,ht⟩ := hd
  have hq : 0 < Q a b c n := by unfold Q; positivity
  rw [ht] at hle hq ⊢
  exact hD.mul (Nat.pos_of_mul_pos_left hq) ((Nat.le_of_mul_le_mul_left hle hp).trans (Nat.le_succ _))

lemma sufficient (ha : 0 < a) (hc : 0 < c) (hr : First (Q a b c) r)
    (hi : IsPractical (initial (Q a b c) r)) : (practicalValues (Q a b c)).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro A
  obtain ⟨s,hs,hl⟩ := auxiliary_primes ha b c r
  let T := ∏ p ∈ s, p
  have ht : 0 < T := prod_pos fun p hp => (hs p hp).2.1.pos
  obtain ⟨M,hM,hm,hroot,hsmall⟩ := base_properties hr hi (A+T)
  obtain ⟨hcrt,he⟩ := append_primes hm.1 hroot s (fun p hp =>
    ⟨(hs p hp).2.1,fun hd => (hs p hp).1.not_ge (hsmall p (hs p hp).2.1 hd),(hs p hp).2.2⟩)
  have hD : IsPractical (M*T) := hm.mul ht (by have := sigma_ge hm.1; omega)
  obtain ⟨n,hn,hle,hd⟩ := hcrt.short hD.1
  have hsig : (a+b+c)*(M*T) ≤ sigma (M*T) := by
    calc
      _ = M * ((a+b+c)*T) := by ring
      _ ≤ sigma M * ∏ p ∈ s, (p+1) := Nat.mul_le_mul (sigma_ge hm.1) hl.le
      _ = _ := he.symm
  have hq := practical_of_short_root hc hD hle hd hsig
  exact ⟨Q a b c n,⟨hq,n,hn,rfl⟩,
    (show A < M by omega).trans_le ((Nat.le_mul_of_pos_right _ ht).trans (Nat.le_of_dvd hq.1 hd))⟩

/-- Theorem 2.3, for the least prime r with unbounded attainable exponents.
The set counts distinct values, not just distinct inputs. -/
theorem theorem_2_3 (ha : 0 < a) (hc : 0 < c) (hr : First (Q a b c) r) :
    (practicalValues (Q a b c)).Infinite ↔ IsPractical (initial (Q a b c) r) :=
  ⟨necessary hr, sufficient ha hc hr⟩

/-- Existence of the test prime and the equivalence in one statement. -/
theorem quadratic_criterion (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ r : ℕ, First (Q a b c) r ∧
      ((practicalValues (Q a b c)).Infinite ↔ IsPractical (initial (Q a b c) r)) := by
  obtain ⟨r,hr⟩ := exists_first ha hb hc
  exact ⟨r,hr,theorem_2_3 ha hc hr⟩

/-- Corollary 2.5 (Wu's conjecture, first part). -/
theorem corollary_2_5 (hab : ¬ 2 ∣ a*b) (hc : 0 < c) (he : 2 ∣ c) :
    (practicalValues (Q a b c)).Infinite := by
  have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hab
  have hr : First (Q a b c) 2 :=
    ⟨Nat.prime_two,lemma_2_4 hab he,fun _ hp hl => (hl.not_ge hp.two_le).elim⟩
  rw [theorem_2_3 ha hc hr, initial, show smaller 2 = ∅ by decide, prod_empty]
  exact practical_one.mul (by decide) (by have := sigma_ge (by decide : 0 < 1); omega)

end Practical
