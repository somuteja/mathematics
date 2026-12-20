module

public import DivisorDensity.Reciprocals
public import Mathlib.Data.Nat.Factorization.Basic

/-! The reciprocal mass of integers with at most k distinct prime divisors. -/
@[expose] public section
noncomputable section
open Finset Real
namespace DivisorDensity

def few (N k : ℕ) := (Ioc 0 N).filter fun n => n.primeFactors.card ≤ k
def mass (N k : ℕ) : ℝ := ∑ n ∈ few N k, (n : ℝ)⁻¹

theorem mem_few {N k n : ℕ} : n ∈ few N k ↔ (0 < n ∧ n ≤ N) ∧ n.primeFactors.card ≤ k := by
  simp only [few, mem_filter, mem_Ioc]

private def assemble (t : ℕ × ℕ × ℕ) := t.1 ^ (t.2.1+1) * t.2.2

private theorem cover (N k : ℕ) : (few N (k+1)).erase 1 ⊆
    (N.primesLE ×ˢ (range N ×ˢ few N k)).image assemble := by
  intro n hn
  obtain ⟨ne,h⟩ := mem_erase.mp hn
  obtain ⟨⟨pos,le⟩,card⟩ := mem_few.mp h
  let p := n.minFac
  have pr : p.Prime := Nat.minFac_prime ne
  have dv : p ∣ n := n.minFac_dvd
  have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dv,pos.ne'⟩
  have epos := pr.factorization_pos_of_dvd pos.ne' dv
  have ele : n.factorization p ≤ N :=
    (Nat.le_mul_of_pos_left _ pr.pos).trans (Nat.mul_factorization_le.trans le)
  let m := n / p ^ n.factorization p
  have sub : m.primeFactors ⊆ n.primeFactors.erase p := by
    intro q hq
    refine mem_erase.mpr ⟨?_, Nat.primeFactors_mono (Nat.ordCompl_dvd n p) pos.ne' hq⟩
    rintro rfl
    exact Nat.not_dvd_ordCompl pr pos.ne' (Nat.mem_primeFactors.mp hq).2.1
  have hcard := card_le_card sub
  rw [card_erase_of_mem hp] at hcard
  refine mem_image.mpr ⟨(p,n.factorization p - 1,m),mem_product.mpr
    ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd pos dv).trans le,pr⟩,mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega), mem_few.mpr
        ⟨⟨Nat.ordCompl_pos p pos.ne', (Nat.ordCompl_le n p).trans le⟩, by dsimp; omega⟩⟩⟩, ?_⟩
  simp only [assemble, Nat.sub_add_cancel epos]
  exact Nat.ordProj_mul_ordCompl_eq_self n p

private theorem geom_bound {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ j ∈ range N, ((p:ℝ)⁻¹) ^ (j+1)) ≤ 2 * (p:ℝ)⁻¹ := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have b : (p:ℝ)⁻¹ ≤ 1 / 2 := by rw [← one_div]; gcongr
  simp only [pow_succ, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < 1 - (p:ℝ)⁻¹ by linarith)
  rw [geom_sum_mul_neg]
  linarith [show 0 ≤ ((p:ℝ)⁻¹)^N by positivity]

private theorem mass_step {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    mass N (k+1) ≤ 1 + 2 * primeSum N * mass N k := by
  let t := N.primesLE ×ˢ (range N ×ˢ few N k)
  have h1 : 1 ∈ few N (k+1) := mem_few.mpr ⟨⟨by decide,hN⟩, by simp⟩
  have hm : 0 ≤ mass N k := sum_nonneg fun _ _ => by positivity
  unfold mass
  rw [← add_sum_erase _ _ h1, Nat.cast_one, inv_one]
  apply add_le_add_right
  calc
    _ ≤ ∑ n ∈ t.image assemble, (n:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (cover N k) fun _ _ _ => by positivity
    _ ≤ ∑ a ∈ t, (assemble a : ℝ)⁻¹ := sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = ∑ p ∈ N.primesLE, (∑ j ∈ range N, ((p:ℝ)⁻¹) ^ (j+1)) * mass N k := by
      simp only [t, sum_product, assemble, Nat.cast_mul, Nat.cast_pow, mul_inv, ← inv_pow,
        mass, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ N.primesLE, 2 * (p:ℝ)⁻¹ * mass N k := by
      exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
        (geom_bound (Nat.mem_primesLE.mp hp).2 _) hm
    _ = _ := by rw [← sum_mul, ← mul_sum]; rfl

theorem mass_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    mass N k ≤ (1 + 2 * primeSum N)^k := by
  have hp : 0 ≤ primeSum N := sum_nonneg fun _ _ => by positivity
  induction k with
  | zero =>
    have eq : few N 0 = {1} := by
      ext n
      rw [mem_few, mem_singleton, Nat.le_zero, card_eq_zero, Nat.primeFactors_eq_empty]
      omega
    simp [mass, eq]
  | succ k ih =>
    refine (mass_step hN k).trans ?_
    rw [pow_succ', add_mul, one_mul]
    exact add_le_add (one_le_pow₀ (by linarith))
      (mul_le_mul_of_nonneg_left ih (by positivity))

end DivisorDensity
