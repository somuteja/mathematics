module

public import ProductSets.Growth

@[expose] public section

/-! # A positive proportion of terms have a prime factor larger than the block -/
namespace ProductSets
open Polynomial Filter Finset Real
open scoped Classical

/-- Indices of the block giving a value divisible by some prime exceeding R. -/
noncomputable def hits (f : ℤ[X]) (r R : ℕ) :=
  (range R).filter fun i => Large R (f.eval ((r+1+i : ℕ) : ℤ)).natAbs

private theorem margin {γ A : ℝ} (h : 1 < A) (hg : A < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y d : ℝ, 0 ≤ x → 1 ≤ d → γ * y ≤ d * x →
      A * y + δ * x ≤ (d - δ) * x := by
  have gp : 0 < γ := by linarith
  refine ⟨(γ-A)/(2*γ), by exact div_pos (sub_pos.mpr hg) (by positivity), ?_⟩
  intro x y d hx hd hy
  have e := mul_le_mul_of_nonneg_left hy (show 0 ≤ A by linarith)
  have e' := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx hd) (sub_nonneg.mpr hg.le)
  field_simp
  nlinarith only [e,e']

private theorem rare {δ d L : ℝ} (hd : 1 ≤ d) (hl : 0 < L) (hδ : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, ∀ s : ℝ, (R : ℝ) ≤ L*s →
      R.primeCounting * d * (d+1) ≤ δ/2 * s := by
  have dp : 0 < d := by linarith
  filter_upwards [pi_small (show 0 < δ / (2 * L * d * (d+1)) by positivity)] with R h
  intro s hs
  calc
    _ ≤ δ / (2 * L * d * (d+1)) * (L*s) * d * (d+1) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (h.trans (mul_le_mul_of_nonneg_left hs (by positivity))) dp.le) (by positivity)
    _ = _ := by field_simp

private theorem transfer {P f : ℤ[X]} (hd : f ∣ P) {M c t S R r : ℕ} (hm : 0 < M)
    (inside : ∀ i ∈ range S, r < point c M t i ∧ point c M t i ≤ r + R ∧
      r + R ≤ 8 * point c M t i) :
    ((range S).filter fun i => Large R (value f c M t i)).card ≤ (hits P r R).card := by
  apply card_le_card_of_injOn (fun i => point c M t i - (r+1))
  · intro i hi
    obtain ⟨hi,p,hp,lt,d⟩ := mem_filter.mp hi
    obtain ⟨h1,h2,_⟩ := inside i hi
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),p,hp,lt,?_⟩
    rw [Nat.add_sub_of_le h1, ← Int.natCast_dvd]
    exact (Int.natCast_dvd.mpr d).trans (eval_dvd hd)
  · intro i hi j hj eq
    have a := (inside i (mem_filter.mp hi).1).1
    have b := (inside j (mem_filter.mp hj).1).1
    have e : point c M t i = point c M t j := by dsimp at eq; omega
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e))

/-- Common estimate behind Corollaries 2.2 and 2.4. The constant is uniform in r. -/
theorem many_large {P f : ℤ[X]} (dv : f ∣ P) (hf : Irreducible f) (deg : 0 < f.natDegree)
    {γ : ℝ} (hg : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ r : ℕ,
      γ * log R ≤ f.natDegree * log (r + (R : ℝ)) → (R : ℝ) ≤ C * (hits P r R).card := by
  obtain ⟨A,hA,hγ⟩ := exists_between hg
  obtain ⟨δ,hδ,hmarg⟩ := margin hA hγ
  obtain ⟨_,hgrow⟩ := log_growth hf.ne_zero
  obtain ⟨c,hc,_⟩ := hgrow.exists
  obtain ⟨M,hm,he⟩ := smooth_estimate hf deg.ne' hc hA
  let D := log (f.eval (c : ℤ)).natAbs
  let d : ℝ := f.natDegree
  let L : ℝ := 8 * (M : ℝ)
  have dl : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ f.natDegree from deg)
  have lp : 0 < L := by unfold L; positivity
  have dp : 0 < d := by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (growth_window hf.ne_zero D hδ)
  refine ⟨L * (d+1) / (δ/2), by positivity, ?_⟩
  filter_upwards [he,window hm c,rare dl lp hδ,eventually_ge_atTop N,
    eventually_ge_atTop 2] with R est hw hpi hn hR
  intro r h
  obtain ⟨t,S,hs,_,hs',sub⟩ := hw r
  have rs : (R : ℝ) ≤ L*S := by unfold L; exact_mod_cast hs'
  let x := log ((r + R : ℕ) : ℝ)
  have xp : 0 < x := log_pos (by exact_mod_cast (show 1 < r+R by omega))
  let v := value f c M t
  have low := hmarg x (log R) d xp.le dl (by simpa [x,d] using h)
  have e (i) (hi : i ∈ range S) : v i ≠ 0 ∧
      D + (A * log R + δ*x) ≤ log (v i) ∧ log (v i) ≤ (d+1)*x := by
    obtain ⟨_,hi',hl⟩ := sub i hi
    obtain ⟨ne,h1,h2⟩ := hN (r+R) (by omega) _ hl hi'
    exact ⟨Int.natAbs_ne_zero.mpr ne,(add_le_add le_rfl low).trans h1,h2⟩
  have bound := est t S hs ((d+1)*x) (by positivity) fun i hi =>
    ⟨(e i hi).1,(e i hi).2.2⟩
  let k := ((range S).filter fun i => Large R (v i)).card
  have comb : (S : ℝ) * (D + (A * log R + δ*x)) ≤
      S * D + S * A * log R + R.primeCounting * d * ((d+1)*x) + k * ((d+1)*x) := by
    have b := sum_le_sum (s := range S) fun i hi => (e i hi).2.1
    rw [sum_const, card_range, nsmul_eq_mul] at b
    exact b.trans bound
  have key : δ / 2 * S ≤ k * (d+1) := by
    apply le_of_mul_le_mul_right _ xp
    nlinarith only [comb,mul_le_mul_of_nonneg_right (hpi S rs) xp.le]
  have kk : (k : ℝ) ≤ (hits P r R).card := Nat.cast_le.mpr (transfer dv hm sub)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right rs hδ.le, mul_le_mul_of_nonneg_left key lp.le,
    mul_le_mul_of_nonneg_left kk (show 0 ≤ L * (d+1) by positivity)]

end ProductSets
