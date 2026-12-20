module

public import ProductSets.Polynomial

@[expose] public section

/-! # Counting distinct nonzero values in Corollaries 2.2 and 2.4 -/
namespace ProductSets
open Polynomial Finset Filter Real
open scoped Classical

/-- Discard zero and repetitions from the indexed large-prime hits. -/
noncomputable def largeValues (P : ℤ[X]) (r R : ℕ) : Finset ℤ :=
  ((hits P r R).image fun i => P.eval ((r+1+i : ℕ) : ℤ)).erase 0

theorem mem_largeValues {P : ℤ[X]} {r R : ℕ} {z : ℤ} :
    z ∈ largeValues P r R ↔ z ≠ 0 ∧ (∃ i < R, P.eval ((r+1+i : ℕ) : ℤ) = z) ∧
      ∃ p : ℕ, p.Prime ∧ R < p ∧ (p : ℤ) ∣ z := by
  simp only [largeValues, hits, mem_erase, mem_image, mem_filter, mem_range, Int.natCast_dvd]
  constructor
  · rintro ⟨ne,i,⟨hi,d⟩,rfl⟩
    exact ⟨ne,⟨i,hi,rfl⟩,d⟩
  · rintro ⟨ne,⟨i,hi,rfl⟩,d⟩
    exact ⟨ne,i,⟨hi,d⟩,rfl⟩

private theorem multiplicity_bound {P : ℤ[X]} (hd : 0 < P.natDegree) (r R : ℕ) :
    (hits P r R).card ≤ P.natDegree * ((largeValues P r R).card + 1) := by
  let v (i : ℕ) := P.eval ((r+1+i : ℕ) : ℤ)
  let T := (hits P r R).image v
  have h : T.card ≤ (largeValues P r R).card + 1 := by
    change T.card ≤ (T.erase 0).card + 1
    rw [card_erase_eq_ite]
    split <;> omega
  apply le_trans _ (Nat.mul_le_mul_left P.natDegree h)
  apply card_le_mul_card_image
  intro z _
  have hp := natDegree_pos_iff_degree_pos.mp hd
  apply le_trans _ ((Multiset.toFinset_card_le _).trans (card_roots_sub_C' (a := z) hp))
  apply card_le_card_of_injOn (fun i => ((r+1+i : ℕ) : ℤ))
  · intro i hi
    exact Multiset.mem_toFinset.mpr ((mem_roots_sub_C hp).mpr (mem_filter.mp hi).2)
  · intro i _ j _ eq
    simpa using eq

private theorem distinct_large {P f : ℤ[X]} (hd : 0 < P.natDegree)
    (dv : f ∣ P) (hf : Irreducible f) (deg : 0 < f.natDegree)
    {γ : ℝ} (hg : 1 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ r : ℕ,
      γ * log R ≤ f.natDegree * log (r + (R : ℝ)) → c * R < (largeValues P r R).card := by
  obtain ⟨C,hC,h⟩ := many_large dv hf deg hg
  let K := C * (P.natDegree : ℝ)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨1 / (2*K),by positivity,?_⟩
  filter_upwards [h,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*K))]
    with R hR hr
  intro r he
  have e : (R : ℝ) ≤ K * ((largeValues P r R).card + 1 : ℝ) := by
    unfold K
    rw [mul_assoc]
    exact (hR r he).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast multiplicity_bound hd r R) hC.le)
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith only [hr,e]

theorem corollary_2_2 {P : ℤ[X]} (hd : 0 < P.natDegree) (h : NonlinearFactor P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ r : ℕ, c * R < (largeValues P r R).card := by
  obtain ⟨f,hf,dv,d⟩ := h
  obtain ⟨c,hc,he⟩ := distinct_large hd dv hf (by omega) (γ := 2) (by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with R hR hr
  intro r
  apply hR
  exact mul_le_mul (by exact_mod_cast d)
    (log_le_log (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (log_natCast_nonneg _) (Nat.cast_nonneg _)

/-- Includes Lemma 2.3 by specialization to a linear polynomial. -/
theorem corollary_2_4 {P : ℤ[X]} (hd : 0 < P.natDegree) {γ : ℝ} (hg : 1 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ r : ℕ, (R : ℝ)^γ ≤ r →
      c * R < (largeValues P r R).card := by
  obtain ⟨f,hf,dv,d⟩ := positive_factor hd
  obtain ⟨c,hc,he⟩ := distinct_large hd dv hf d hg
  refine ⟨c,hc,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with R hR hr
  intro r le
  apply hR
  have e := log_le_log (by positivity : (0 : ℝ) < (R : ℝ)^γ)
    (le.trans (le_add_of_nonneg_right (Nat.cast_nonneg R)))
  rw [log_rpow (by positivity)] at e
  exact e.trans (le_mul_of_one_le_left (by rw [← Nat.cast_add]; exact log_natCast_nonneg _)
    (by exact_mod_cast (show 1 ≤ f.natDegree from d)))

end ProductSets
