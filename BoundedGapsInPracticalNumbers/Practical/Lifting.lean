module

public import Practical.Order
public import Practical.Cyclotomic

@[expose] public section

open Nat Finset
namespace Practical

def E (m : ℕ) : ℕ := 4 * (3^m - 1)

variable {m n p a d : ℕ}

lemma E_large (hn : 0 < n) : 3^n + 1 ≤ E n := by
  have := Nat.le_self_pow hn.ne' 3
  unfold E
  omega

lemma E_ge_eight (hn : 0 < n) : 8 ≤ E n := by
  have := Nat.le_self_pow hn.ne' 3
  unfold E
  omega

lemma E_layer (hm : 0 < m) (hp : p.Prime) (hc : ¬p ∣ m) (v : ℕ) :
    E (m*p^(v+1)) = E (m*p^v) * ∏ d ∈ m.divisors, Q (p^(v+1)*d) := by
  have hp0 := hp.pos
  unfold E
  rw [← Q_prod (Nat.mul_pos hm (pow_pos hp0 (v+1))),
      ← Q_prod (Nat.mul_pos hm (pow_pos hp0 v)), layer hm hp v,
      prod_union (layer_disjoint hp hc v),prod_image (mul_inj (pow_pos hp0 _)).injOn,mul_assoc]

lemma Q_pos (hn : 0 < n) : 0 < Q n :=
  lt_trans (by positivity) (cyclotomic_bound hn).1

/-- The loss of one power of three per preceding divisor. -/
lemma layer_lower (ha : 0 < a) (hc : a.Coprime m) {s : Finset ℕ} (hs : s ⊆ m.divisors) :
    3^(totient a * s.sum totient) ≤ 3^s.card * ∏ d ∈ s, Q (a*d) := by
  calc
    _ = ∏ d ∈ s, 3^(totient a * totient d) := by
      rw [prod_pow_eq_pow_sum,Finset.mul_sum]
    _ ≤ ∏ d ∈ s, 3 * Q (a*d) := by
      apply Finset.prod_le_prod
      intro d hd
      have hd0 := pos_of_mem_divisors (hs hd)
      have had := Nat.mul_pos ha hd0
      rw [← totient_mul (hc.of_dvd_right (dvd_of_mem_divisors (hs hd)))]
      have h := Nat.mul_le_mul_left 3 (cyclotomic_bound had).1.le
      rw [← pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (totient_pos.mpr had)] at h
      exact h
    _ = _ := by rw [prod_mul_distrib,prod_const]

lemma absorb_layer (hn : 0 < n) (hE : B (E n)) (hmn : m ≤ n)
    (ha : 1 < a) (han : a ≤ n) (hc : a.Coprime m)
    {s : Finset ℕ} (ho : Ordered totient 0 s) (hs : s ⊆ m.divisors) :
    B (E n * ∏ d ∈ s, Q (a*d)) := by
  have hnE : 3^n ≤ E n := le_trans (Nat.le_succ _) (E_large hn)
  have ha0 : 0 < a := by omega
  induction ho with
  | start =>
    rw [prod_singleton,mul_one]
    apply hE.mul_le (Q_pos ha0)
    exact (cyclotomic_bound ha0).2.le.trans
      ((Nat.pow_le_pow_right (by decide) (show totient a + 1 ≤ n from
        (totient_lt a ha).trans_le han)).trans hnE)
  | @step s d _ hf hb ih =>
    have hs' := (subset_insert d s).trans hs
    have hd := hs (mem_insert_self d s)
    have had := Nat.mul_pos ha0 (pos_of_mem_divisors hd)
    rw [prod_insert hf,mul_left_comm (E n),mul_comm (Q _)]
    apply (ih hs').mul_le (Q_pos had)
    have hcard := (card_le_card hs).trans ((card_divisors_le_self m).trans hmn)
    rw [card_insert_of_notMem hf] at hcard
    rw [add_zero] at hb
    have hb' := Nat.mul_le_mul_left (totient a) hb
    rw [← totient_mul (hc.of_dvd_right (dvd_of_mem_divisors hd))] at hb'
    calc
      _ ≤ 3 ^ (totient (a*d) + 1) := (cyclotomic_bound had).2.le
      _ ≤ 3 ^ (totient a * s.sum totient + 1) := Nat.pow_le_pow_right (by decide)
        (Nat.succ_le_succ hb')
      _ = 3 * 3 ^ (totient a * s.sum totient) := pow_succ' _ _
      _ ≤ 3 * (3^s.card * ∏ x ∈ s, Q (a*x)) :=
        Nat.mul_le_mul_left _ (layer_lower ha0 hc hs')
      _ = 3^(s.card+1) * ∏ x ∈ s, Q (a*x) := by rw [pow_succ',mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) hcard).trans hnE)

/-- The odd-prime lifting lemma. The same argument works for any prime
coprime to m that satisfies p ≤ m. Here v is the old exponent. -/
theorem odd_lifting (h : B m) (hp : p.Prime) (hc : ¬p ∣ m) (hle : p ≤ m)
    (v : ℕ) (hE : B (E (m*p^v))) : B (E (m*p^(v+1))) := by
  rw [E_layer h.1 hp hc v]
  apply absorb_layer (Nat.mul_pos h.1 (pow_pos hp.pos _)) hE
    (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
    (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero v)) _
    ((hp.coprime_iff_not_dvd.mpr hc).pow_left _) h.totient_order Subset.rfl
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hle

lemma E_double (hn : 0 < n) (h : B (E n)) : B (E (n*2)) := by
  have he : E (n*2) = E n * (3^n+1) := by
    unfold E
    rw [pow_mul, pow_two, mul_assoc, Nat.sub_mul, mul_add, mul_one, one_mul]
    omega
  rw [he]
  exact h.mul_le (Nat.succ_pos _) (E_large hn)

theorem B.four : B 4 := B.two.mul_le (m := 2) (by decide) (by decide)

theorem B.E_mem (h : B n) : B (E n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := h.1
    by_cases he : n = 1
    · rw [he]
      exact B.four.mul_le (m := 2) (by decide) (by decide)
    obtain ⟨p,hp,hd,v,e⟩ := split_max (by omega : 1 < n)
    have hm := h.prior_mem p
    have hi := ih _ (prior_smaller hn hp hd) hm
    rw [e]
    suffices ∀ i : ℕ, B (E (prior n p * p^i)) from this (v+1)
    intro i
    induction i with
    | zero => simpa using hi
    | succ i hi' =>
      by_cases he : p = 2
      · subst p
        rw [pow_succ,← mul_assoc]
        exact E_double (Nat.mul_pos hm.1 (pow_pos (by decide) i)) hi'
      · exact odd_lifting hm hp (fun d => (lt_irrefl p) (prior_lt_prime hp d))
          (h.2 p hp hd he) i hi'

end Practical
