module

public import DivisorDensity.Main

/-! Two checks on the density formula, including the empty support convention. -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace DivisorDensity

theorem modulus_zero (r : ℕ) : modulus r (fun _ => 0) = 1 := by
  have h : Matches r (fun _ => 0) (fun _ => 0) := by
    intro i hi
    simp [series, PowerSeries.coeff_one, (mem_Ioc.mp hi).1.ne']
  have e : active r (fun _ => 0) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hm,ne⟩ := mem_filter.mp hi
    exact ne (unique_exponents (matches_exponents _ _) h i hm)
  simp [modulus, e]

/-- For the coefficients of 1 - X^d through any degree at least d, the
modulus is d. In particular the two coefficients (0, -1) give density 1/2. -/
theorem modulus_single {d r : ℕ} (hd : 0 < d) (hr : d ≤ r) :
    modulus r (fun i => if i = d then -1 else 0) = d := by
  let k := fun i : ℕ => if i = d then (1:ℤ) else 0
  let a := fun i : ℕ => if i = d then (-1:ℤ) else 0
  have hs : series r k = block d := by
    unfold series
    rw [prod_eq_single_of_mem d (mem_Ioc.mpr ⟨hd,hr⟩)]
    · simp [k]
    · intro i _ h
      simp [k,h]
  have h : Matches r a k := by
    intro i hi
    rw [hs, block_val hd]
    by_cases e : i = d <;>
      simp [a, PowerSeries.coeff_one, (mem_Ioc.mp hi).1.ne', PowerSeries.coeff_X_pow, e, hd.ne']
  have e : active r a = {d} := by
    ext i
    rw [active, mem_filter, mem_singleton]
    by_cases hm : i ∈ Ioc 0 r
    · rw [unique_exponents (matches_exponents _ _) h i hm]
      simp [k,hm]
    · have ne : i ≠ d := by rintro rfl; exact hm (mem_Ioc.mpr ⟨hd,hr⟩)
      simp [hm,ne]
  change (active r a).lcm id = d
  simp [e]

theorem density_half :
    Tendsto (fun N : ℕ => (countGood 2 (fun i => if i = 2 then -1 else 0) N : ℝ) / N)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  simpa only [modulus_single (by decide : 0 < 2) le_rfl, Nat.cast_ofNat] using
    natural_density 2 (fun i => if i = 2 then -1 else 0)

end DivisorDensity
