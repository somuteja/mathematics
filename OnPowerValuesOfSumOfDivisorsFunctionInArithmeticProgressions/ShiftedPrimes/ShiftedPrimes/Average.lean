import ShiftedPrimes.Estimates
import BombieriVinogradov.Assembly.PrimeCountingConversion.Main

/-! Specialize the averaged discrepancy to the distinct moduli a q.
The total error is bounded once at each endpoint, outside the q sum. -/

open Finset Filter Real Topology BombieriVinogradov
open scoped Classical
noncomputable section
namespace ShiftedPrimes

def total (a b : ℕ) (Q : Finset ℕ) (y : ℝ) :=
  ∑ q ∈ Q, ((part (a*q) (residue a b q) y).card : ℝ)

def weight (a : ℕ) (Q : Finset ℕ) :=
  ∑ q ∈ Q, (1 : ℝ) / (a*q).totient

private theorem discrepancy {m d : ℕ} [NeZero m] (hd : d.Coprime m)
    {y : ℝ} (hy : 0 ≤ y) :
    |((part m d y).card : ℝ) - count y / m.totient| ≤ maxPrimeDiscrepancy y m := by
  have he : Real.primeCountingZMod y m (ZMod.unitOfCoprime d hd) = (part m d y).card := by
    rw [Real.primeCountingZMod, ZMod.coe_unitOfCoprime, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, mem_coe, part, mem_filter, mem_primes hy,
      ZMod.natCast_eq_natCast_iff']
    tauto
  rw [← he]
  exact le_ciSup (Finite.bddAbove_range (primeDiscrepancy y m)) (ZMod.unitOfCoprime d hd)

theorem average {θ : ℝ} (hθ : θ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℕ}, 0 < a → b.Coprime a →
      ∀ (Q : Finset ℕ) (y : ℝ), 3 ≤ y →
      (∀ q ∈ Q, q.Prime ∧ a < q ∧ (a : ℝ)*q ≤ y^θ) →
      |total a b Q y - count y * weight a Q| ≤ C * y / (log y)^2 := by
  obtain ⟨C,hC,hbv⟩ := (statement_iff_average.mp
    PrimeCountingConversion.weighted_to_prime_counting) θ hθ 2 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro a b ha hb Q y hy hQ
  have h := hbv y hy
  rw [Real.rpow_two] at h
  refine le_trans ?_ h
  unfold weight total averagePrimeDiscrepancy
  rw [mul_sum, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hinj : Set.InjOn (fun q => a*q) (Q : Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ha he
  apply le_trans (b := ∑ n ∈ Q.image (fun q => a*q), maxPrimeDiscrepancy y n)
  · rw [sum_image hinj]
    apply sum_le_sum
    intro q hq
    obtain ⟨hp,hlt,_⟩ := hQ q hq
    have hc := (hp.coprime_iff_not_dvd.mpr fun h => hlt.not_ge (Nat.le_of_dvd ha h)).symm
    rw [← mul_div_assoc, mul_one]
    let : NeZero (a*q) := ⟨(Nat.mul_pos ha hp.pos).ne'⟩
    exact discrepancy (residue_spec hc hb hp.pos).1 (by linarith)
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    obtain ⟨hp,_,hle⟩ := hQ q hq
    exact mem_Icc.mpr ⟨Nat.mul_pos ha hp.pos,
      (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) θ)).mpr (by exact_mod_cast hle)⟩
  · intro n hn _
    let : NeZero n := ⟨(show 0 < n from (mem_Icc.mp hn).1).ne'⟩
    exact (abs_nonneg _).trans (le_ciSup (Finite.bddAbove_range (primeDiscrepancy y n)) 1)

theorem weight_lower {a : ℕ} (ha : 0 < a) {x u v : ℝ}
    (hx : 1 ≤ x) (ha' : (a : ℝ) ≤ x^u)
    (hw : (v-u)/2 ≤ ∑ q ∈ window x u v, (1 : ℝ)/q) :
    (v-u)/2 / a.totient ≤ weight a (window x u v) := by
  apply le_trans (div_le_div_of_nonneg_right hw (Nat.cast_nonneg _))
  rw [Finset.sum_div]
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,hlt,_⟩ := (mem_window (by linarith)).mp hq
  have hc := (hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.cast_lt.mp (ha'.trans_lt hlt)).not_ge (Nat.le_of_dvd ha h)).symm
  have hpa := Nat.totient_pos.mpr ha
  have hpq := Nat.totient_pos.mpr hp.pos
  rw [Nat.totient_mul hc, Nat.cast_mul, div_div, mul_comm (q : ℝ)]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le _)) (by positivity))

end ShiftedPrimes
