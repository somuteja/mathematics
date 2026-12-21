module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Counting zero sums

The character elimination argument is adapted from Alford, Granville and Pomerance,
*There are infinitely many Carmichael numbers*, Theorem 1.1. We also need a lower
bound on the **number** of zero sums. We cover the Boolean lattice by adjoining
short remainders to zero sums, then estimate the size of a Hamming ball.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SigmaPowers
variable {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq ι]

def zeros (s : Finset ι) (f : ι → G) := s.powerset.filter fun u => ∑ i ∈ u, f i = 0

omit [Fintype G] [DecidableEq ι] in
lemma mem_zeros {s u : Finset ι} {f : ι → G} :
    u ∈ zeros s f ↔ u ⊆ s ∧ ∑ i ∈ u, f i = 0 := by simp [zeros]

lemma expansion (s : Finset ι) (f : ι → G) (w : ι → ℂ) :
    (∑ χ : AddChar G ℂ, ∏ i ∈ s, (1 + w i * χ (f i))) =
      (Fintype.card G : ℂ) * ∑ u ∈ zeros s f, ∏ i ∈ u, w i := by
  have aux (χ : AddChar G ℂ) (u : Finset ι) :
      ∏ i ∈ u, χ (f i) = χ (∑ i ∈ u, f i) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => rw [prod_insert ha, sum_insert ha, ih, AddChar.map_add_eq_mul]
  simp_rw [prod_one_add, prod_mul_distrib, aux]
  rw [sum_comm, zeros, sum_filter, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← mul_sum, AddChar.sum_apply_eq_ite]
  split <;> simp [mul_comm]

omit [Fintype G] in
private lemma thin {k : ℕ} (hk : 0 < k) (x : G) (hx : k • x = 0)
    (B : Finset (AddChar G ℂ)) :
    ∃ z : ℂ, z ≠ 0 ∧ ((B.filter fun χ => χ x ≠ z).card : ℝ) ≤
      (1 - 1 / (k : ℝ)) * B.card := by
  let R := (Polynomial.nthRoots k (1 : ℂ)).toFinset
  have hm (z : ℂ) : z ∈ R ↔ z ^ k = 1 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hk]
  obtain ⟨z,hz,hmax⟩ := R.exists_max_image (fun z => (B.filter fun χ => χ x = z).card)
    ⟨1, (hm _).mpr (one_pow _)⟩
  refine ⟨z, fun h => ?_, ?_⟩
  · simpa [h, zero_pow hk.ne'] using (hm _).mp hz
  have hle := card_le_mul_card_image_of_maps_to (s := B) (t := R) (f := fun χ => χ x)
    (fun χ _ => (hm _).mpr (by rw [← AddChar.map_nsmul_eq_pow, hx, AddChar.map_zero_eq_one]))
    _ hmax
  have hc : B.card ≤ (B.filter fun χ => χ x = z).card * k :=
    hle.trans (Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)))
  have he := B.card_filter_add_card_filter_not (fun χ => χ x = z)
  have hr : (0 : ℝ) < k := by positivity
  have haux : ((B.filter fun χ => χ x ≠ z).card : ℝ) * k + B.card ≤ (B.card : ℝ) * k := by
    exact_mod_cast (show (B.filter fun χ => χ x ≠ z).card * k + B.card ≤ B.card * k by
      nlinarith)
  field_simp
  nlinarith

omit [Fintype G] in
private lemma eliminate {k : ℕ} (hk : 0 < k) (f : ι → G) (hf : ∀ i, k • f i = 0)
    (s : Finset ι) (B : Finset (AddChar G ℂ))
    (h : (1 - 1 / (k : ℝ)) ^ s.card * B.card < 1) :
    ∃ w : ι → ℂ, ∀ χ ∈ B, ∏ i ∈ s, (1 + w i * χ (f i)) = 0 := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    simp only [card_empty, pow_zero, one_mul, Nat.cast_lt_one] at h
    exact ⟨0, by simp [card_eq_zero.mp h]⟩
  | @insert a s ha ih =>
    obtain ⟨z,hz,hle⟩ := thin hk _ (hf a) B
    have hp : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr
      (div_le_self (by norm_num) (by exact_mod_cast hk))
    rw [card_insert_of_notMem ha, pow_succ, mul_assoc] at h
    obtain ⟨w,hw⟩ := ih _ (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hle (pow_nonneg hp _)) h)
    refine ⟨Function.update w a (-z⁻¹), ?_⟩
    intro χ hχ
    rw [prod_insert ha, Function.update_self]
    by_cases he : χ (f a) = z
    · simp [he, hz]
    ·
      apply mul_eq_zero_of_right
      refine Eq.trans (prod_congr rfl fun i hi => ?_) (hw χ (mem_filter.mpr ⟨hχ,he⟩))
      rw [Function.update_of_ne (show i ≠ a by rintro rfl; contradiction)]

lemma zero_exists {k : ℕ} (hk : 0 < k) (f : ι → G) (hf : ∀ i, k • f i = 0)
    (s : Finset ι) (h : (1 - 1 / (k : ℝ)) ^ s.card * Fintype.card G < 1) :
    ∃ u ∈ zeros s f, u.Nonempty := by
  obtain ⟨w,hw⟩ := eliminate hk f hf s univ (by simpa using h)
  by_contra! hn
  have he : zeros s f = {∅} := by
    ext u
    rw [mem_singleton]
    exact ⟨fun hu => hn u hu, by rintro rfl; simp [mem_zeros]⟩
  have e := expansion s f w
  rw [sum_eq_zero hw, he] at e
  simp at e
  exact (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := G)).ne') e.symm

lemma lower {k D : ℕ} (hk : 0 < k) (f : ι → G) (hf : ∀ i, k • f i = 0)
    (s : Finset ι) (hD : (1 - 1 / (k : ℝ)) ^ D * Fintype.card G < 1)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (2 : ℝ) ^ s.card * r ^ D ≤ ((zeros s f).card : ℝ) * (1 + r) ^ s.card := by
  let A := s.powerset.filter fun v => v.card ≤ D
  have hcover : s.powerset.card ≤ ((zeros s f) ×ˢ A).card := by
    apply card_le_card_of_surjOn (fun p => p.1 ∪ p.2)
    intro u hu
    have hus := mem_powerset.mp hu
    let B := u.powerset.filter fun v => ∑ i ∈ v, f i = ∑ i ∈ u, f i
    obtain ⟨v, hv, hmin⟩ := B.exists_min_image card ⟨u, by simp [B]⟩
    obtain ⟨hvu, he⟩ := mem_filter.mp hv
    have hsub := mem_powerset.mp hvu
    refine ⟨(u \ v, v), mem_product.mpr ⟨mem_zeros.mpr ⟨sdiff_subset.trans hus, ?_⟩,
      mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans hus), ?_⟩⟩, sdiff_union_of_subset hsub⟩
    · exact add_right_cancel ((sum_sdiff hsub).trans (by rw [zero_add, he]))
    · by_contra! hl
      have hp : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr
        (div_le_self (by norm_num) (by exact_mod_cast hk))
      obtain ⟨w, hw, hn⟩ := zero_exists hk f hf v (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp (by simp) hl.le)
          (Nat.cast_nonneg _)) hD)
      obtain ⟨hwv, hz⟩ := mem_zeros.mp hw
      have hm := hmin (v \ w) (mem_filter.mpr
        ⟨mem_powerset.mpr (sdiff_subset.trans hsub), by
          simpa [hz, he] using (sum_sdiff (f := f) hwv)⟩)
      have := card_sdiff_add_card_eq_card hwv
      have := card_pos.mpr hn
      omega
  rw [card_product, card_powerset] at hcover
  have hb : (A.card : ℝ) * r ^ D ≤ (1 + r) ^ s.card := by
    calc
      _ = ∑ _v ∈ A, r ^ D := by simp
      _ ≤ ∑ v ∈ A, r ^ v.card := sum_le_sum fun v hv =>
        pow_le_pow_of_le_one hr.le hr' (mem_filter.mp hv).2
      _ ≤ ∑ v ∈ s.powerset, r ^ v.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = _ := by simpa using (prod_one_add (f := fun _ => r) s).symm
  calc
    _ ≤ ((zeros s f).card : ℝ) * A.card * r ^ D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcover) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; gcongr

end SigmaPowers
