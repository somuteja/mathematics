module

public import ProductSets.Field
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-! # Counting roots in arithmetic progressions -/
namespace ProductSets
open Polynomial Finset
open scoped Classical nonZeroDivisors

theorem simple_outside {f : ℤ[X]} (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    ∃ N : ℕ, ∀ p > N, ∀ x : ℤ, (p : ℤ) ∣ f.eval x → ¬(p : ℤ) ∣ f.derivative.eval x := by
  have irr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive hd)).mp hf
  obtain ⟨u,v,h⟩ := irr.separable
  rw [derivative_map] at h
  obtain ⟨a,ha,hu⟩ := IsLocalization.integerNormalization_spec ℤ⁰ u
  obtain ⟨b,hb,hv⟩ := IsLocalization.integerNormalization_spec ℤ⁰ v
  let U := C b * IsLocalization.integerNormalization ℤ⁰ u
  let V := C a * IsLocalization.integerNormalization ℤ⁰ v
  have e : U * f + V * f.derivative = C (a*b) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    simp only [U,V, Polynomial.map_add, Polynomial.map_mul, map_C, hu, hv]
    simp only [zsmul_eq_mul, map_mul, algebraMap_int_eq, Int.coe_castRingHom, map_intCast]
    linear_combination (a : ℚ[X]) * b * h
  have nz := Int.natAbs_pos.mpr (mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    (mem_nonZeroDivisors_iff_ne_zero.mp hb))
  refine ⟨(a*b).natAbs, fun p hp x h1 h2 => hp.not_ge (Nat.le_of_dvd nz (Int.natCast_dvd.mp ?_))⟩
  have eq := congrArg (eval x) e
  simp only [eval_add, eval_mul, eval_C] at eq
  rw [← eq]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

private theorem lift_unique {p : ℕ} (hp : p.Prime) (k : ℕ) {f : ℤ[X]} {x y : ℤ}
    (hx : (p : ℤ)^k ∣ f.eval x) (hy : (p : ℤ)^k ∣ f.eval y)
    (he : (p : ℤ) ∣ x - y) (hs : ¬(p : ℤ) ∣ f.derivative.eval y) :
    (p : ℤ)^k ∣ x - y := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := y)
  have diff := congrArg (eval x) hq
  simp only [eval_sub, eval_C, eval_mul, eval_X] at diff
  have der := congrArg (fun g => eval y (derivative g)) hq
  simp at der
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right k (b := eval x q)
  · intro h
    apply hs
    rw [der]
    simpa using dvd_sub h (he.trans (sub_dvd_eval_sub x y q))
  · rw [← diff]
    exact dvd_sub hx hy

/-- A block of S consecutive indices on a progression of step M. -/
def point (c M t i : ℕ) := c + M * (t + i)

theorem root_count {p : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hn : ¬(p : ℤ) ∣ f.leadingCoeff)
    (c M t S : ℕ) (hm : ¬p ∣ M) {k : ℕ} (hk : 0 < k)
    (hs : k = 1 ∨ ∀ x : ℤ, (p : ℤ) ∣ f.eval x → ¬(p : ℤ) ∣ f.derivative.eval x) :
    ((range S).filter fun i => p^k ∣ (f.eval (point c M t i : ℤ)).natAbs).card ≤
      rho f p * (S / p^k + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let F := f.map (Int.castRingHom (ZMod p))
  let A := F.roots.toFinset
  let X (i : ℕ) : ℤ := point c M t i
  let T := (range S).filter fun i => p^k ∣ (f.eval (X i)).natAbs
  have dv (i) (hi : i ∈ T) : (p : ℤ)^k ∣ f.eval (X i) := by
    rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (mem_filter.mp hi).2
  have dp (i) (hi : i ∈ T) : (p : ℤ) ∣ f.eval (X i) :=
    (dvd_pow_self _ hk.ne').trans (dv i hi)
  have pp := Nat.prime_iff_prime_int.mp hp
  have same (i j) (hi : i ∈ T) (hj : j ∈ T) (eq : (X i : ZMod p) = (X j : ZMod p)) :
      i ≡ j [MOD p^k] := by
    have d : (p : ℤ) ∣ X j - X i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, eq, sub_self]
    have d' : (p : ℤ)^k ∣ X j - X i := by
      rcases hs with h | h
      · simpa [h] using d
      exact lift_unique hp k (dv j hj) (dv i hi) d (h _ (dp i hi))
    rw [show X j - X i = (M : ℤ) * (j - (i : ℤ)) by unfold X point; push_cast; ring] at d'
    rw [Nat.modEq_iff_dvd, Nat.cast_pow]
    exact pp.pow_dvd_of_dvd_mul_left k (by exact_mod_cast hm) d'
  rw [rho_eq, ← card_range (S / p ^ k + 1), ← card_product]
  apply card_le_card_of_injOn (fun i => ((X i : ZMod p), i / p^k))
  · intro i hi
    refine mem_product.mpr ⟨Multiset.mem_toFinset.mpr (mem_roots'.mpr ⟨?_,?_⟩),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))⟩
    · intro hz
      apply hn
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e := congrArg (fun g => coeff g f.natDegree) hz
      simpa only [coeff_map, coeff_natDegree, coeff_zero, Int.coe_castRingHom] using e
    · change eval (Int.castRingHom (ZMod p) (X i)) _ = 0
      rw [eval_map_apply, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dp i hi
  · intro i hi j hj e
    have eq : i % p^k = j % p^k := same i j hi hj (congrArg Prod.fst e)
    have eq' : i / p^k = j / p^k := congrArg Prod.snd e
    exact (Nat.div_add_mod i (p^k)).symm.trans (by rw [eq, eq', Nat.div_add_mod])

end ProductSets
