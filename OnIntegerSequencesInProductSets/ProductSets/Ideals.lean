module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

/-! # A one-sided Mertens estimate by counting ideals

Counting multiples of prime ideals of norm p up to X costs at most log X
per ideal. Taking X a large constant times R makes the ideal counting
asymptotic uniform for every p ≤ R.
-/

noncomputable section
namespace ProductSets
open NumberField Ideal Finset Filter Real
open scoped Classical nonZeroDivisors Topology

variable (K : Type) [Field K] [NumberField K]

private def box (x : ℝ) : Finset (Ideal (𝓞 K))⁰ :=
  (finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌊x⌋₊).toFinset

private theorem mem_box {x : ℝ} (hx : 0 ≤ x) (I : (Ideal (𝓞 K))⁰) :
    I ∈ box K x ↔ (absNorm I.val : ℝ) ≤ x := by
  simp [box, Nat.le_floor_iff hx]

private theorem box_limit :
    Tendsto (fun x : ℝ => ((box K x).card : ℝ) / x) atTop (𝓝 (dedekindZeta_residue K)) := by
  refine (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change (Nat.card ↥{I : (Ideal (𝓞 K))⁰ | (absNorm I.val : ℝ) ≤ x} : ℝ) / x = _
  rw [Nat.card_coe_set_eq, show {I : (Ideal (𝓞 K))⁰ | (absNorm I.val : ℝ) ≤ x} =
      ↑(box K x) by ext; simp [mem_box K hx] , Set.ncard_coe_finset]

private theorem multiples {x : ℝ} (hx : 0 ≤ x) (P : Ideal (𝓞 K))
    (hp : 0 < absNorm P) :
    (box K (x / absNorm P)).card ≤
      ((box K x).filter fun I => P ∣ I.val).card := by
  have pn : P ≠ 0 := fun h => by simp [h] at hp
  let Q : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero pn⟩
  apply card_le_card_of_injOn (fun I => Q * I)
  · intro I hi
    refine mem_filter.mpr ⟨(mem_box K hx _).mpr ?_, dvd_mul_right P I.val⟩
    change (absNorm (P * I.val) : ℝ) ≤ x
    rw [map_mul, Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < absNorm P)).mp
      ((mem_box K (by positivity) _).mp hi)
  · exact (mul_right_injective Q).injOn

private theorem count_cost {x : ℝ} (hx : 1 ≤ x) (S : Finset (Ideal (𝓞 K)))
    (hs : ∀ P ∈ S, Nat.Prime (absNorm P)) :
    ∑ P ∈ S, ((box K (x / absNorm P)).card : ℝ) * log (absNorm P) ≤
      (box K x).card * log x := by
  have irr (P) (h : P ∈ S) := irreducible_of_irreducible_absNorm (hs P h)
  calc
    _ ≤ ∑ P ∈ S, ∑ I ∈ box K x, if P ∣ I.val then log (absNorm P) else 0 := by
      apply sum_le_sum
      intro P hp
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (multiples K (by linarith) P (hs P hp).pos))
        (log_nonneg (by exact_mod_cast (hs P hp).one_lt.le))
    _ ≤ _ := by
      rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro I hi
      rw [← sum_filter]
      let T := S.filter fun P => P ∣ I.val
      have hd : ∏ P ∈ T, P ∣ I.val := by
        apply prod_dvd_of_isRelPrime _ (fun P h => (mem_filter.mp h).2)
        intro P h Q k ne
        have ip := irr P (mem_filter.mp h).1
        exact ip.isRelPrime_iff_not_dvd.mpr fun d =>
          ne (associated_iff_eq.mp (ip.associated_of_dvd (irr Q (mem_filter.mp k).1) d))
      have hl := Nat.le_of_dvd (absNorm_pos_of_nonZeroDivisors I) (map_dvd absNorm hd)
      rw [map_prod] at hl
      have pos (P) (h : P ∈ T) : (0 : ℝ) < absNorm P :=
        Nat.cast_pos.mpr (hs P (mem_filter.mp h).1).pos
      rw [← log_prod (fun P h => (pos P h).ne')]
      apply log_le_log (prod_pos pos)
      rw [← Nat.cast_prod]
      exact (Nat.cast_le.mpr hl).trans ((mem_box K (by linarith) I).mp hi)

/-- Uniformly for every set of distinct prime ideals of rational prime norm ≤ R. -/
theorem ideal_mertens {a : ℝ} (ha : 1 < a) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset (Ideal (𝓞 K)),
      (∀ P ∈ S, Nat.Prime (absNorm P) ∧ absNorm P ≤ R) →
      ∑ P ∈ S, log (absNorm P) / (absNorm P) ≤ a * log R := by
  let c := dedekindZeta_residue K
  have hc : 0 < c := dedekindZeta_residue_pos K
  obtain ⟨l,hl,hlc⟩ := exists_between (show c / a < c from
    (div_lt_iff₀ (by linarith)).mpr (by nlinarith))
  have lp : 0 < l := lt_trans (by exact div_pos hc (by linarith)) hl
  obtain ⟨u,hu,hul⟩ := exists_between ((div_lt_iff₀ (by linarith : 0 < a)).mp hl)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (((box_limit K).eventually (Ioo_mem_nhds hlc hu)).and (eventually_ge_atTop 1))
  have hm := (hM M le_rfl).2
  have ht : Tendsto (fun R : ℕ => log R) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (u * log M / (l * a - u))),
    eventually_ge_atTop 1] with R hr hR
  intro S hs
  have rm : M ≤ M * R := le_mul_of_one_le_right (by linarith) (by exact_mod_cast hR)
  have pos : 0 < M * (R : ℝ) := by linarith
  have hu' := (div_lt_iff₀ pos).mp (hM _ rm).1.2
  apply le_of_mul_le_mul_left _ (mul_pos lp pos)
  calc
    _ ≤ ∑ P ∈ S, ((box K (M * R / absNorm P)).card : ℝ) * log (absNorm P) := by
      rw [mul_sum]
      apply sum_le_sum
      intro P hp
      have pp := (hs P hp).1
      have pp' : (0 : ℝ) < absNorm P := by exact_mod_cast pp.pos
      have hmp : M ≤ M * R / absNorm P := (le_div_iff₀ pp').mpr
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (hs P hp).2) (by linarith))
      have hh := (lt_div_iff₀ (show 0 < M * R / absNorm P by linarith)).mp (hM _ hmp).1.1
      rw [← mul_div_assoc, mul_div_right_comm, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hh.le (log_nonneg (by exact_mod_cast pp.one_lt.le))
    _ ≤ _ := count_cost K (hm.trans rm) S (fun P h => (hs P h).1)
    _ ≤ u * (M * R) * log (M * R) :=
      mul_le_mul_of_nonneg_right hu'.le (log_nonneg (hm.trans rm))
    _ ≤ _ := by
      rw [log_mul (by linarith) (by positivity)]
      have hd := (div_le_iff₀ (sub_pos.mpr hul)).mp hr
      nlinarith only [mul_le_mul_of_nonneg_left hd pos.le]

end ProductSets
