module

public import DivisorDensity.FewFactors

/-! Count exceptions by summing log n via the von Mangoldt identity. -/
@[expose] public section
noncomputable section
open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
namespace DivisorDensity

private theorem log_sum_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (∑ n ∈ few ⌊x⌋₊ k, log n) ≤ (log 4 + 4) * x * mass ⌊x⌋₊ k := by
  let s := few ⌊x⌋₊ k
  let pairs := s.sigma Nat.divisors
  let T := s.sigma (fun m => Ioc 0 ⌊x / m⌋₊)
  let splitPair : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1 / z.2, z.2⟩
  have recover : ∀ z ∈ pairs, (splitPair z).1 * (splitPair z).2 = z.1 :=
    fun _ hz => Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
  have inj : Set.InjOn splitPair pairs := by
    rintro ⟨n,d⟩ hn ⟨m,e⟩ hm eq
    have he : n = m := by
      calc
        n = _ := (recover _ hn).symm
        _ = _ := congrArg (fun w : Σ _ : ℕ, ℕ => w.1 * w.2) eq
        _ = m := recover _ hm
    have hd : d = e := congrArg Sigma.snd eq
    exact Sigma.ext he (heq_of_eq hd)
  have sub : pairs.image splitPair ⊆ T := by
    intro z hz
    obtain ⟨⟨n,d⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,hd⟩ := mem_sigma.mp h
    obtain ⟨⟨hn,le⟩,hc⟩ := mem_few.mp hs
    have dv := (Nat.mem_divisors.mp hd).1
    have pos := Nat.div_pos (Nat.le_of_dvd hn dv) (Nat.pos_of_mem_divisors hd)
    refine mem_sigma.mpr ⟨mem_few.mpr ⟨⟨pos,(Nat.div_le_self n d).trans le⟩,
      (card_le_card (Nat.primeFactors_mono (Nat.div_dvd_of_dvd dv) hn.ne')).trans hc⟩,
      mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, ?_⟩⟩
    change d ≤ ⌊x / (↑(n/d) : ℝ)⌋₊
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity), mul_comm, ← Nat.cast_mul, Nat.div_mul_cancel dv]
    exact (Nat.cast_le.mpr le).trans (Nat.floor_le hx)
  calc
    _ = ∑ z ∈ pairs, Λ z.2 := by
      rw [sum_sigma]
      simp only [vonMangoldt_sum, s]
    _ ≤ ∑ z ∈ T, Λ z.2 := sum_le_sum_of_injOn splitPair inj sub
      (fun _ _ => le_rfl) (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ ∑ m ∈ s, (log 4 + 4) * (x / m) := by
      rw [sum_sigma]
      exact sum_le_sum fun m _ => psi_le_const_mul_self (by positivity)
    _ = _ := by simp only [mass, s, mul_sum, div_eq_mul_inv, mul_assoc]

/-- An explicit upper bound for the number of positive n ≤ x with ω(n) ≤ k. -/
theorem few_bound {x : ℝ} (hx : 2 ≤ x) (hl : 1 ≤ log (log x)) (k : ℕ) :
    ((few ⌊x⌋₊ k).card : ℝ) * log x ≤
      (log 4 + 5) * x * (27 * log (log x)) ^ k := by
  have hx0 : 0 < x := by linarith
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hb : primeSum ⌊x⌋₊ ≤ 9 + 4 * log (log x) := by
    apply (primeSum_le hn).trans
    have hn' : (1:ℝ) < ⌊x⌋₊ := by exact_mod_cast hn
    gcongr
    · exact log_pos hn'
    · exact Nat.floor_le hx0.le
  have hm : mass ⌊x⌋₊ k ≤ (27 * log (log x))^k := by
    apply (mass_le (by omega) k).trans
    have hp : 0 ≤ primeSum ⌊x⌋₊ := sum_nonneg fun _ _ => by positivity
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h4 : 0 < log 4 := log_pos (by norm_num)
  calc
    _ = ∑ _n ∈ few ⌊x⌋₊ k, log x := by simp
    _ ≤ ∑ n ∈ few ⌊x⌋₊ k, (log n + x * (n : ℝ)⁻¹) := by
      refine sum_le_sum fun n h => ?_
      have hp : (0:ℝ) < n := by exact_mod_cast (mem_few.mp h).1.1
      have b := log_le_sub_one_of_pos (div_pos hx0 hp)
      rw [log_div hx0.ne' hp.ne', div_eq_mul_inv] at b
      linarith
    _ = (∑ n ∈ few ⌊x⌋₊ k, log n) + x * mass ⌊x⌋₊ k := by rw [sum_add_distrib, ← mul_sum]; rfl
    _ ≤ (log 4 + 4) * x * mass ⌊x⌋₊ k + x * mass ⌊x⌋₊ k :=
      add_le_add_left (log_sum_le hx0.le k) _
    _ = (log 4 + 5) * x * mass ⌊x⌋₊ k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

end DivisorDensity
