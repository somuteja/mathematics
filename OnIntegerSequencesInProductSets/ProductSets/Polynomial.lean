module

public import ProductSets.Large
public import ProductSets.Short

@[expose] public section

/-! # Theorem 2.8. Polynomial blocks in complex product sets -/
namespace ProductSets
open Polynomial Finset Filter Real
open scoped Classical

def NonlinearFactor (P : ℤ[X]) : Prop :=
  ∃ f : ℤ[X], Irreducible f ∧ f ∣ P ∧ 2 ≤ f.natDegree

/-- The uniform big-O convention. The threshold and constant are chosen before
the starting point and the finite set, and work for every sufficiently long block. -/
def UniformBound (P : ℤ[X]) (condition : ℕ → ℕ → Prop) (size : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (r : ℕ) (B : Finset ℂ),
    condition r R → Block P B r R → (R : ℝ) ≤ C * size B.card

theorem positive_factor {P : ℤ[X]} (hd : 0 < P.natDegree) :
    ∃ f : ℤ[X], Irreducible f ∧ f ∣ P ∧ 0 < f.natDegree := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hd
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu] at hd
  | mul a f ha hf ih =>
    by_cases h : 0 < f.natDegree
    · exact ⟨f,hf,dvd_mul_right _ _,h⟩
    rw [natDegree_mul hf.ne_zero ha, Nat.eq_zero_of_not_pos h,zero_add] at hd
    obtain ⟨g,hg,dg,pg⟩ := ih hd
    exact ⟨g,hg,dvd_mul_of_dvd_right dg _,pg⟩

private theorem linear_estimate {P f : ℤ[X]} (hP : P ≠ 0) (dv : f ∣ P)
    (hf : Irreducible f) (hd : 0 < f.natDegree) {γ : ℝ} (hg : 1 < γ)
    {q : ℕ → ℕ → Prop}
    (growth : ∀ r R, 2 ≤ R → q r R → γ * log R ≤ f.natDegree * log (r + (R : ℝ))) :
    UniformBound P q Nat.cast := by
  obtain ⟨C,hc,he⟩ := many_large dv hf hd hg
  refine ⟨C * (((P.natDegree : ℝ)+1) * 2), by positivity, ?_⟩
  filter_upwards [he,eventually_ge_atTop (P.leadingCoeff.natAbs + 2)] with R h hR
  intro r B hq hb
  have cnt := sparse_block hP hb (a := r+1) (S := R) (k := 1) (by omega) (by omega)
    (hits P r R) (filter_subset _ _) (by
      intro i hi
      obtain ⟨_,p,hp,lt,d⟩ := mem_filter.mp hi
      exact ⟨p,hp,by omega,by omega,d⟩)
  have le : ((hits P r R).card : ℝ) ≤ (P.natDegree + 1 : ℝ) * (2 * B.card) := by
    rw [mul_one] at cnt
    exact_mod_cast cnt.trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.sub_le _ _))
  exact (h r (growth r R (by omega) hq)).trans
    ((mul_le_mul_of_nonneg_left le hc.le).trans (by apply le_of_eq; ring))

/-- Theorem 2.8(1). No constraint on the starting index. -/
theorem nonlinear_bound {P : ℤ[X]} (hP : P ≠ 0) (h : NonlinearFactor P) :
    UniformBound P (fun _ _ => True) Nat.cast := by
  obtain ⟨f,hf,dv,hd⟩ := h
  apply linear_estimate hP dv hf (by omega) (γ := 2) (by norm_num)
  intro r R hR _
  exact mul_le_mul (by exact_mod_cast hd)
    (log_le_log (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (log_natCast_nonneg _) (Nat.cast_nonneg _)

/-- Theorem 2.8(2), in fact valid for any nonconstant polynomial. -/
theorem far_bound {P : ℤ[X]} (hd : 0 < P.natDegree) {γ : ℝ} (hg : 1 < γ) :
    UniformBound P (fun r R => (R : ℝ)^γ < r) Nat.cast := by
  have hP : P ≠ 0 := by intro e; simp [e] at hd
  obtain ⟨f,hf,dv,d⟩ := positive_factor hd
  apply linear_estimate hP dv hf d hg
  intro r R hR hr
  have rp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have e := log_le_log (by positivity : (0 : ℝ) < (R : ℝ)^γ)
    (hr.le.trans (le_add_of_nonneg_right (Nat.cast_nonneg R)))
  rw [log_rpow rp] at e
  exact e.trans (le_mul_of_one_le_left (by rw [← Nat.cast_add]; exact log_natCast_nonneg _)
    (by exact_mod_cast (show 1 ≤ f.natDegree from d)))

/-- Theorem 2.8(3). -/
theorem near_bound {P : ℤ[X]} (hd : 0 < P.natDegree) (hn : ¬ NonlinearFactor P)
    {γ : ℝ} (hg : 1 < γ) :
    UniformBound P (fun r R => (r : ℝ) ≤ (R : ℝ)^γ) (fun n => n * log n) := by
  have hP : P ≠ 0 := by intro e; simp [e] at hd
  obtain ⟨f,hf,dv,d⟩ := positive_factor hd
  have h : f.natDegree = 1 := by
    by_contra h
    exact hn ⟨f,hf,dv,by omega⟩
  obtain ⟨C,hc,he⟩ := short_bound hP dv h hg
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [he, move_log hc] with R hr hlog
  intro r B le hb
  rw [← mul_assoc]
  exact hlog _ (hr r B le hb)

/-- All three cases of Theorem 2.8. In (1) the bound is independent of γ. -/
theorem theorem_2_8 (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) :
    (NonlinearFactor P → UniformBound P (fun _ _ => True) Nat.cast) ∧
    (¬ NonlinearFactor P → ∀ γ : ℝ, 1 < γ →
      UniformBound P (fun r R => (R : ℝ)^γ < r) Nat.cast ∧
      UniformBound P (fun r R => (r : ℝ) ≤ (R : ℝ)^γ) (fun n => n * log n)) :=
  ⟨nonlinear_bound (leadingCoeff_ne_zero.mp hl.ne'), fun hn _ hg =>
    ⟨far_bound hd hg, near_bound hd hn hg⟩⟩

end ProductSets
