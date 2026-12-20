module

public import ProductSets.Residues
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-! # Logarithmic cost of the smooth terms -/
namespace ProductSets
open Polynomial Finset Real Filter
open scoped Classical

def value (f : ℤ[X]) (c M t i : ℕ) : ℕ := (f.eval (point c M t i : ℤ)).natAbs

def Large (R n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ R < p ∧ p ∣ n

/-- Count the contribution of one prime by summing its divisibility levels. -/
private theorem levels (v : ℕ → ℕ) {p S d : ℕ} (hp : p.Prime) (hS : 0 < S)
    (hn : ∀ i ∈ range S, v i ≠ 0)
    (h : ∀ k : ℕ, 0 < k → ((range S).filter fun i => p^k ∣ v i).card ≤ d * (S / p^k + 1))
    {H : ℝ} (hu : ∀ i ∈ range S, log (v i) ≤ H) :
    ∑ i ∈ range S, ((v i).factorization p : ℝ) * log p ≤
      d * ((S : ℝ) / (p - 1 : ℕ) * log p + H) := by
  let e (i : ℕ) := (v i).factorization p
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range S) e (nonempty_range_iff.mpr hS.ne')
  let m := e j
  have total : ∑ i ∈ range S, e i ≤ d * (S / (p-1) + m) := by
    calc
      _ = ∑ i ∈ range S, ∑ k ∈ Ico 1 (m+1), if p^k ∣ v i then 1 else 0 := by
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        have eq : (Ico 1 (m+1)).filter (fun k => p^k ∣ v i) = Icc 1 (e i) := by
          ext k
          have em : e i ≤ m := hmax i hi
          simp only [mem_filter, mem_Ico, hp.pow_dvd_iff_le_factorization (hn i hi), mem_Icc]
          unfold e at *
          omega
        rw [eq,Nat.card_Icc]
        omega
      _ ≤ ∑ k ∈ Ico 1 (m+1), d * (S / p^k + 1) := by
        rw [sum_comm]
        apply sum_le_sum
        intro k hk
        simpa only [← sum_filter,sum_const,smul_eq_mul,mul_one] using
          (show ((range S).filter fun i => p^k ∣ v i).card ≤ _ from h k (mem_Ico.mp hk).1)
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one,Nat.card_Ico,Nat.add_sub_cancel]
        exact Nat.mul_le_mul_left d (Nat.add_le_add_right (Nat.geom_sum_Ico_le hp.two_le S _) _)
  have lp := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
  have cost : (m : ℝ) * log p ≤ H := by
    have div : p^m ∣ v j := (hp.pow_dvd_iff_le_factorization (hn j hj)).mpr le_rfl
    rw [← log_pow, ← Nat.cast_pow]
    exact (log_le_log (by have := hp.pos; positivity)
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (hn j hj)) div))).trans (hu j hj)
  rw [← sum_mul, ← Nat.cast_sum]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr total) lp)
  rw [Nat.cast_mul,Nat.cast_add,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right Nat.cast_div_le lp) cost)
    (Nat.cast_nonneg _)

private theorem bad_primes {f : ℤ[X]} {N c : ℕ} (hc : (f.eval (c : ℤ)).natAbs ≤ N)
    (hn : f.eval (c : ℤ) ≠ 0) (t i : ℕ) {p : ℕ} (hp : p.Prime) (hle : p ≤ N) :
    (value f c (N.factorial ^ 2) t i).factorization p ≤
      (f.eval (c : ℤ)).natAbs.factorization p := by
  let a := (f.eval (c : ℤ)).natAbs
  have ha : a ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have div : p^(a.factorization p + 1) ∣ N.factorial ^ 2 := by
    rw [pow_succ,sq]
    exact mul_dvd_mul (((hp.pow_dvd_iff_le_factorization ha).mpr le_rfl).trans
      (Nat.dvd_factorial (Nat.pos_of_ne_zero ha) hc)) (Nat.dvd_factorial hp.pos hle)
  by_contra! gt
  have hv := (hp.pow_dvd_iff_le_factorization (n := value f c (N.factorial ^ 2) t i)
    (by intro h; rw [h] at gt; simp at gt)).mpr gt
  apply Nat.pow_succ_factorization_not_dvd ha hp
  change _ ∣ (f.eval (point c (N.factorial ^ 2) t i : ℤ)).natAbs at hv
  have dv := Int.natCast_dvd.mpr hv
  apply Int.natCast_dvd.mp
  have eq : ((p^(a.factorization p + 1) : ℕ) : ℤ) ∣
      (point c (N.factorial ^ 2) t i : ℤ) - c := by
    rw [point, Nat.cast_add, add_sub_cancel_left]
    exact_mod_cast dvd_mul_of_dvd_left div (t+i)
  simpa using dvd_sub dv (eq.trans (sub_dvd_eval_sub _ _ f))

private theorem log_split {R N a n : ℕ}
    (bad : ∀ p : ℕ, p.Prime → p ≤ N → n.factorization p ≤ a.factorization p)
    (smooth : ¬Large R n) :
    log n ≤ log a + ∑ p ∈ R.primesLE with N < p, (n.factorization p : ℝ) * log p := by
  let S := a.primeFactors ∪ n.primeFactors ∪ R.primesLE
  have h1 : a.factorization.support ⊆ S := by simp [S]
  have h2 : n.factorization.support ⊆ S := by simp [S]; grind
  rw [log_nat_eq_sum_factorization n, log_nat_eq_sum_factorization a,
    Finsupp.sum_of_support_subset _ h1 _ (by simp), Finsupp.sum_of_support_subset _ h2 _ (by simp)]
  let T := R.primesLE.filter (N < ·)
  have st : T ⊆ S := (filter_subset _ _).trans subset_union_right
  change _ ≤ _ + ∑ p ∈ T, (n.factorization p : ℝ) * log p
  rw [show T = S.filter (· ∈ T) by rw [filter_mem_eq_inter, inter_eq_right.mpr st],
    sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have lp : 0 ≤ log p := by
    by_cases z : p = 0
    · simp [z]
    exact log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero z)
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) (a.factorization p)) lp
  split_ifs with h
  · exact le_add_of_nonneg_left pos
  rw [add_zero]
  apply mul_le_mul_of_nonneg_right _ lp
  apply Nat.cast_le.mpr
  by_cases hd : p ∈ n.primeFactors
  · obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp hd
    exact bad p hp (le_of_not_gt fun lt => h (mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨le_of_not_gt fun gt => smooth ⟨p,hp,gt,d⟩,hp⟩,lt⟩))
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hd
    exact hd.le.trans (Nat.zero_le _)


/-- Allow a little slack for the higher powers of each prime. -/
private theorem adjust {b : ℝ} (hb : 1 < b) {p S : ℕ} (hp : p.Prime)
    (big : 1 / (b-1) < (p : ℝ) - 1) :
    (S : ℝ) / (p - 1 : ℕ) * log p ≤ S * b * (log p / p) := by
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have e : (p : ℝ) ≤ b * (p - 1) := by
    nlinarith [(div_lt_iff₀ (sub_pos.mpr hb)).mp big]
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left e (mul_nonneg (Nat.cast_nonneg (α := ℝ) S)
    (log_natCast_nonneg p))]

private theorem one_term {v : ℕ → ℕ} {H : ℝ} {a N R : ℕ}
    (i : ℕ) (hu : log (v i) ≤ H)
    (bad : ∀ p : ℕ, p.Prime → p ≤ N → (v i).factorization p ≤ a.factorization p) :
    log (v i) ≤ log a + (∑ p ∈ R.primesLE with N < p,
      ((v i).factorization p : ℝ) * log p) + if Large R (v i) then H else 0 := by
  split_ifs with h
  · exact le_add_of_nonneg_of_le (add_nonneg (log_natCast_nonneg _) (sum_nonneg fun p _ =>
      mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p))) hu
  rw [add_zero]
  exact log_split bad h

/-- Uniform estimate for a progression avoiding high powers of the exceptional primes.
The last summand charges one full term for every index with a large prime factor. -/
theorem smooth_estimate {f : ℤ[X]} (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    {c : ℕ} (hc : f.eval (c : ℤ) ≠ 0) {A : ℝ} (hA : 1 < A) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ R : ℕ in atTop, ∀ t S : ℕ, 0 < S → ∀ H : ℝ, 0 ≤ H →
      (∀ i ∈ range S, value f c M t i ≠ 0 ∧ log (value f c M t i) ≤ H) →
      ∑ i ∈ range S, log (value f c M t i) ≤
        S * log (f.eval (c : ℤ)).natAbs + S * A * log R +
        R.primeCounting * (f.natDegree : ℝ) * H +
        ((range S).filter fun i => Large R (value f c M t i)).card * H := by
  obtain ⟨a,ha,ha'⟩ := exists_between hA
  let b := A / a
  have ap : 0 < a := by linarith
  have hb : 1 < b := (one_lt_div ap).mpr ha'
  obtain ⟨n,hn⟩ := root_mertens hf hd ha
  obtain ⟨m,hm⟩ := simple_outside hf hd
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (b - 1) + 1)
  let N := n + m + k + f.leadingCoeff.natAbs + (f.eval (c : ℤ)).natAbs
  let M := N.factorial ^ 2
  refine ⟨M, pow_pos (Nat.factorial_pos _) _, ?_⟩
  filter_upwards [hn] with R hr
  intro t S hS H hH top
  let v := value f c M t
  let T := R.primesLE.filter (N < ·)
  have spec (p) (h : p ∈ T) : p.Prime ∧ N < p ∧ p ≤ R := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primesLE.mp h1).2,h2,(Nat.mem_primesLE.mp h1).1⟩
  have main := hr T (by
    intro p h
    obtain ⟨pp,hp,le⟩ := spec p h
    exact ⟨pp,by unfold N at hp; omega,le⟩)
  have col (p) (h : p ∈ T) :
      ∑ i ∈ range S, ((v i).factorization p : ℝ) * log p ≤
        S * b * (rho f p * (log p / p)) + f.natDegree * H := by
    obtain ⟨pp,hp,_⟩ := spec p h
    have big : 1 / (b - 1) < (p : ℝ) - 1 := by
      have lt : (k : ℝ) < p := by exact_mod_cast (show k < p by unfold N at hp; omega)
      linarith
    have lc : ¬(p : ℤ) ∣ f.leadingCoeff := by
      intro d
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf.ne_zero))
        (Int.natCast_dvd.mp d)
      unfold N at hp
      omega
    have nd : ¬p ∣ M := fun d => hp.not_ge (pp.dvd_factorial.mp (pp.dvd_of_dvd_pow d))
    apply le_trans (levels v (d := rho f p) pp hS (fun i hi => (top i hi).1)
      (fun l hl => root_count pp lc c M t S nd hl (.inr (hm p (by unfold N at hp; omega))))
      (fun i hi => (top i hi).2))
    rw [mul_add, mul_left_comm (S * b)]
    exact add_le_add (mul_le_mul_of_nonneg_left (adjust hb pp big) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rho_le pp f)) hH)
  have cost : ∑ p ∈ T, ∑ i ∈ range S, ((v i).factorization p : ℝ) * log p ≤
      S * A * log R + R.primeCounting * (f.natDegree : ℝ) * H := by
    apply le_trans (sum_le_sum col)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    apply add_le_add
    · apply le_trans (mul_le_mul_of_nonneg_left main (by positivity : 0 ≤ (S : ℝ) * b))
      have : b * a = A := div_mul_cancel₀ _ ap.ne'
      exact le_of_eq (by rw [← this]; ring)
    · rw [← mul_assoc]
      have le : T.card ≤ R.primeCounting := by
        rw [← Nat.primesLE_card_eq_primeCounting]
        exact card_le_card (filter_subset _ _)
      gcongr
  rw [sum_comm] at cost
  apply le_trans (sum_le_sum (fun i hi => one_term (v := v) (R := R) (N := N) i (top i hi).2
    (fun p => bad_primes (p := p) (N := N) (f := f) (by unfold N; omega) hc t i)))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter,
    sum_const,nsmul_eq_mul,add_assoc ((S : ℝ) * log _) (_ * A * _) ]
  exact add_le_add (add_le_add le_rfl cost) le_rfl

end ProductSets
