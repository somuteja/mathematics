import Sumsets.Fast

/-! Equal lower and upper densities for 0 < a = b < 1.
Use the first floor(a(2i+1)) points between i² and (i+1)². -/
noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

def square (i : ℕ) := i^2
def cut (a : ℝ) (i : ℕ) := square i + ⌊a*(2*i+1)⌋₊

theorem equal_translates {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Universal (bands square (cut a)) a a := by
  have ht : Tendsto square atTop atTop :=
    tendsto_atTop_mono (fun i : ℕ => show i ≤ square i by unfold square; nlinarith) tendsto_id
  have hsq (i : ℕ) : square (i+1) = square i + (2*i+1) := by unfold square; ring
  have hb (i : ℕ) : square i ≤ cut a i ∧ cut a i ≤ square (i+1) := by
    unfold cut; rw [hsq]
    refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left ?_ _⟩
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_trans (Nat.floor_le (by positivity)) _
    push_cast
    exact mul_le_of_le_one_left (by positivity) ha'.le
  have pat := pattern ht (show Monotone square from fun i j h => Nat.pow_le_pow_left h _)
    (monotone_nat_of_le_succ fun i => (hb i).2.trans (hb (i+1)).1) (Eventually.of_forall hb)
  intro B hf hn
  obtain ⟨E,f⟩ := pat.translate hf hn
  let S := bands square (cut a) + B
  have hr : Relative square (cut a) 1 := by
    apply approx (tendsto_const_nhds (x:=(1:ℝ))) (small 3)
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hl : 0 < square i := by unfold square; positivity
    have hu := hl.trans_le (hb i).1
    have h : (square i:ℝ) ≤ cut a i := Nat.cast_le.mpr (hb i).1
    have h' := (hb i).2
    rw [hsq] at h'
    have h1 := Nat.cast_le (α:=ℝ) |>.mpr h'
    push_cast at h1
    have h2 : (i:ℝ)^2 = square i := by simp [square]
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one (by positivity)).mpr h)),
      neg_sub,sub_div' (by positivity : (cut a i:ℝ) ≠ 0),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (1:ℝ) ≤ i by exact_mod_cast hi]
  have l : Tendsto (fun i => D S (square i)) atTop (𝓝 a) := by
    obtain ⟨I,hI⟩ := eventually_atTop.mp f.blocks
    let F := |C S (square I) - a*square I|
    let K := 2*E+1
    have hK : 0 ≤ K := by unfold K; linarith [f.err]
    have main (i : ℕ) (hi : I ≤ i) :
        |C S (square i) - a*square i| ≤ F+i*K := by
      induction i,hi using Nat.le_induction with
      | base => exact le_add_of_nonneg_right (by positivity)
      | succ i hi ih =>
        obtain ⟨hl,hu,hc,hg⟩ := hI i hi
        obtain ⟨h1,h2⟩ := abs_le.mp (hc _ hl le_rfl)
        have g := (step S hu).1
        have lc : ↑(cut a i) = (square i:ℝ) + ↑⌊a*(2*i+1)⌋₊ := by simp [cut]
        have ls : ↑(square (i+1)) = (square i:ℝ) + (2*i+1) := by rw [hsq]; push_cast; rfl
        have lf := Nat.floor_le (by positivity : 0 ≤ a*(2*i+1))
        have uf := Nat.lt_floor_add_one (a*(2*i+1))
        rw [abs_le,Nat.cast_succ,ls]
        rw [lc] at h1 h2
        obtain ⟨ih1,ih2⟩ := abs_le.mp ih
        unfold K S at *
        constructor <;> linarith only [h1,h2,hg,g,lf,uf,ih1,ih2,f.err]
    have he : Tendsto (fun i : ℕ => F/square i + K/i) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((small F).comp ht).add (small K)
    apply approx (tendsto_const_nhds (x:=a)) he
    filter_upwards [eventually_ge_atTop I,eventually_gt_atTop 0] with i hi hp
    have h : (0:ℝ) < square i := by unfold square; positivity
    rw [D,div_sub' h.ne',mul_comm (square i:ℝ) a,abs_div,abs_of_pos h]
    apply (div_le_div_of_nonneg_right (main i hi) h.le).trans
    apply le_of_eq
    unfold square
    push_cast
    field_simp
  exact f.pair ha.le le_rfl ha'.le l (by simpa using f.finish hr l)

end Sumsets
