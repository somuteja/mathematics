module
public import Coefficients.Estimate
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Maxima over actual integer polynomial divisors and sharp estimates. -/
@[expose] public section
noncomputable section
open Finset Polynomial Filter ArithmeticFunction
namespace Coefficients

theorem A_eq (s : Finset ℕ) (r : ℕ) :
    A s r = ((∏ i ∈ s, normalized i : ℤ[X]).coeff r : ℝ) := by
  simp [A, factors_val]

/-- Maximum absolute coefficient. `H_isGreatest` proves equivalence with (6). -/
def H (r n : ℕ) : ℝ :=
  n.divisors.powerset.sup' ⟨∅,mem_powerset.mpr (empty_subset _)⟩ fun s => |A s r|

theorem le_H {n : ℕ} (r : ℕ) {s : Finset ℕ} (hs : s ⊆ n.divisors) :
    |A s r| ≤ H r n := le_sup' (fun s => |A s r|) (mem_powerset.mpr hs)

theorem H_isGreatest (r : ℕ) {n : ℕ} (hn : 0 < n) :
    IsGreatest {x : ℝ | ∃ f : ℤ[X], f ∣ X ^ n - 1 ∧ x = |(f.coeff r : ℝ)|} (H r n) := by
  constructor
  · obtain ⟨s,hs,e⟩ := exists_mem_eq_sup' (s := n.divisors.powerset) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
      (fun s => |A s r|)
    refine ⟨∏ i ∈ s, normalized i, ?_, by rw [← A_eq]; exact e⟩
    rw [← neg_sub, ← normalized_prod hn]
    exact dvd_neg.mpr (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs))
  rintro _ ⟨f,hd,rfl⟩
  have dv : f ∣ ∏ i ∈ n.divisors, normalized i := by
    rw [normalized_prod hn, ← neg_sub]
    exact dvd_neg.mpr hd
  have aux (g : ℤ[X]) (hg : g.coeff 0 = 1) (dg : g ∣ ∏ i ∈ n.divisors, normalized i) :
      |(g.coeff r : ℝ)| ≤ H r n := by
    obtain ⟨s,hs,rfl⟩ := extract (fun _ => Nat.pos_of_mem_divisors) hg dg
    rw [← A_eq]
    exact le_H r hs
  obtain ⟨g,hg⟩ := dv
  have e := congrArg (fun p : ℤ[X] => p.coeff 0) hg.symm
  simp [coeff_mul, coeff_zero_prod] at e
  rcases Int.eq_one_or_neg_one_of_mul_eq_one e with h|h
  · exact aux f h ⟨g,hg⟩
  · simpa using aux (-f) (by simp [h]) (neg_dvd.mpr ⟨g,hg⟩)

theorem total {n : ℕ} (hn : 1 < n) : trace 0 (factors n.divisors) = 0 := by
  rw [← linear, factors_val, normalized_prod (by omega : 0 < n), coeff_coe]
  simp [coeff_one,coeff_X_pow,hn.ne]

theorem half {n : ℕ} (hn : 1 < n) {s : Finset ℕ} (hs : s ⊆ n.divisors) :
    |T s 0| ≤ D n / 2 := by
  have e : T (n.divisors \ s) 0 + T s 0 = 0 := by
    rw [T,T, trace_sum, trace_sum, ← Int.cast_add, sum_sdiff hs, ← trace_sum, total hn, Int.cast_zero]
  have bd (t : Finset ℕ) (ht : t ⊆ n.divisors) : |T t 0| ≤ (t.card : ℝ) := by
    unfold T
    rw [trace_sum]
    norm_cast
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ ∈ t, (1 : ℤ) := sum_le_sum fun i hi => by
        simpa using trace_bound 0 (Nat.pos_of_mem_divisors (ht hi))
      _ = _ := by simp
  have g := bd _ (sdiff_subset (s := n.divisors) (t := s))
  rw [eq_neg_of_add_eq_zero_left e, abs_neg, card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs)] at g
  unfold D
  linarith [bd s hs]

theorem sharp_half {n : ℕ} (hn : 1 < n) (sq : Squarefree n) :
    ∃ s ⊆ n.divisors, T s 0 = D n / 2 := by
  let s := n.divisors.filter (fun i => trace 0 (factor i) = 1)
  have hs : s ⊆ n.divisors := filter_subset ..
  have a : trace 0 (factors s) = s.card := by
    rw [trace_sum, sum_congr rfl (g := fun _ => (1 : ℤ)) (fun _ hi => (mem_filter.mp hi).2)]
    simp [s]
  have b : trace 0 (factors (n.divisors \ s)) = -((n.divisors \ s).card : ℤ) := by
    rw [trace_sum, sum_congr rfl (g := fun _ => (-1 : ℤ)) ?_]
    · simp
    intro i hi
    obtain ⟨h,ne⟩ := mem_sdiff.mp hi
    have e : trace 0 (factor i) ≠ 1 := fun he => ne (mem_filter.mpr ⟨h,he⟩)
    rw [trace_zero (Nat.pos_of_mem_divisors h)] at e ⊢
    have v := abs_moebius_eq_one_of_squarefree (sq.squarefree_of_dvd (Nat.mem_divisors.mp h).1)
    rcases abs_eq (by decide : (0:ℤ) ≤ 1) |>.mp v with hv|hv <;> omega
  have eq := sum_sdiff (f := fun i => trace 0 (factor i)) hs
  simp only [← trace_sum, a,b,total hn,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at eq
  refine ⟨s,hs,?_⟩
  rw [T,a,D,eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
  exact_mod_cast (show (s.card : ℤ) * 2 = n.divisors.card by omega)

def leading (r : ℕ) : ℝ := 1 / (2 ^ r * r.factorial : ℝ)

theorem leading_pos (r : ℕ) : 0 < leading r := by
  unfold leading
  have := Nat.factorial_pos r
  positivity

theorem leading_eq (r n : ℕ) :
    (r.factorial : ℝ) * (leading r * D n ^ r) = (D n / 2) ^ r := by
  have := Nat.factorial_pos r
  rw [leading,div_pow]
  field_simp

theorem theorem_4_1 (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      H r n ≤ leading r * D n ^ r + c * D n ^ (r-1) := by
  obtain ⟨C,hC,h⟩ := estimate r
  have fp : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  refine ⟨(C+1)/r.factorial,by positivity, fun n hn => ?_⟩
  have hd := D_one hn
  have dp : 0 < D n := by linarith
  obtain ⟨s,hs,e⟩ := exists_mem_eq_sup' (s := n.divisors.powerset) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    (fun s => |A s r|)
  have sub := mem_powerset.mp hs
  rw [H,e]
  apply le_of_mul_le_mul_left _ fp
  rw [mul_add, leading_eq, ← mul_assoc, mul_div_cancel₀ _ fp.ne']
  have g := abs_sub_abs_le_abs_sub ((r.factorial : ℝ) * A s r) (T s 0 ^ r)
  rw [abs_mul, abs_of_pos fp, abs_pow] at g
  have v := h n hn s sub
  have p : |T s 0| ^ r ≤ (D n / 2) ^ r + D n ^ (r-1) := by
    by_cases he : n = 1
    · have t : |T s 0| ≤ D n := by simpa using T_bound 0 sub
      rw [show D n = 1 by simp [D,he]] at t ⊢
      rw [one_pow]
      exact (pow_le_one₀ (abs_nonneg _) t).trans (le_add_of_nonneg_left (by positivity))
    exact (pow_le_pow_left₀ (abs_nonneg _) (half (by omega) sub) r).trans
      (le_add_of_nonneg_right (by positivity))
  linarith

theorem squarefree_lower (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 < n → Squarefree n →
      leading r * D n ^ r - c * D n ^ (r-1) ≤ H r n := by
  obtain ⟨C,hC,h⟩ := estimate r
  have fp : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  refine ⟨(C+1)/r.factorial,by positivity, fun n hn sq => ?_⟩
  obtain ⟨s,hs,e⟩ := sharp_half hn sq
  have hp : 0 < n := by omega
  have v := (abs_le.mp (h n hp s hs)).1
  rw [e] at v
  apply le_trans _ ((le_abs_self _).trans (le_H r hs))
  apply le_of_mul_le_mul_left _ fp
  rw [mul_sub, leading_eq, ← mul_assoc, mul_div_cancel₀ _ fp.ne']
  have dp : 0 < D n := by linarith [D_one hp]
  linarith [show 0 ≤ D n ^ (r-1) by positivity]

theorem D_primorial (k : ℕ) : D (primorial k) = (2 : ℝ) ^ k.primeCounting := by
  unfold D
  rw [Nat.card_divisors (primorial_ne_zero k)]
  have e : ∀ p ∈ (primorial k).primeFactors, (primorial k).factorization p + 1 = 2 :=
    fun p hp => by rw [Nat.factorization_eq_one_of_squarefree (squarefree_primorial k)
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  rw [prod_congr rfl e, prod_const, primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]
  norm_cast

theorem D_tendsto : Tendsto (fun k => D (primorial k)) atTop atTop := by
  simp_rw [D_primorial]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp Nat.tendsto_primeCounting

theorem theorem_4_3 (r : ℕ) :
    ∃ (c : ℝ) (a : ℕ → ℕ), 0 < c ∧ Tendsto (fun k => D (a k)) atTop atTop ∧
      ∀ k, 0 < a k ∧ leading r * D (a k) ^ r - c * D (a k) ^ (r-1) ≤ H r (a k) := by
  obtain ⟨c,hc,h⟩ := squarefree_lower r
  refine ⟨c, fun k => primorial (k+2),hc,D_tendsto.comp (tendsto_add_atTop_nat 2),
    fun k => ⟨primorial_pos _,h _ ?_ (squarefree_primorial _)⟩⟩
  exact Nat.le_of_dvd (primorial_pos _) (Nat.prime_two.dvd_primorial_iff.mpr (by omega))

end Coefficients
