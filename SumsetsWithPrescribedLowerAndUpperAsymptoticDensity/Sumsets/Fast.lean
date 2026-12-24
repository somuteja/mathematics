import Sumsets.Translates
import Sumsets.LemmaTwo

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

variable {L R : ℕ → ℕ} {S : Set ℕ} {c d E : ℝ}

def Relative (L R : ℕ → ℕ) (c : ℝ) :=
  Tendsto (fun i => (L i : ℝ)/R i) atTop (𝓝 c)

theorem Flow.finish (f : Flow S L R 1 E) (h : Relative L R c)
    (l : Tendsto (fun i => D S (L i)) atTop (𝓝 d)) :
    Tendsto (fun i => D S (R i)) atTop (𝓝 (d*c+(1-c))) := by
  apply approx ((l.mul h).add (tendsto_const_nhds.sub h)) ((small E).comp f.rtop)
  filter_upwards [f.blocks,f.top.eventually (eventually_gt_atTop 0)] with i hi hp
  have hl : (0:ℝ) < L i := by positivity
  have hr := hl.trans_le (Nat.cast_le.mpr hi.1)
  simp only [D,Function.comp_apply]
  rw [show C S (L i)/L i*((L i:ℝ)/R i)+(1-(L i:ℝ)/R i) =
    (C S (L i)+((R i:ℝ)-L i))/R i by field_simp,
    ← sub_div,abs_div,abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  simpa [sub_add_eq_sub_sub] using hi.2.2.1 _ hi.1 le_rfl

theorem Flow.start (f : Flow S L R 1 E) (h : Relative R (fun i => L (i+1)) c)
    (u : Tendsto (fun i => D S (R i)) atTop (𝓝 d)) :
    Tendsto (fun i => D S (L i)) atTop (𝓝 (d*c)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  apply approx (u.mul h) ((small E).comp (f.top.comp (tendsto_add_atTop_nat 1)))
  filter_upwards [f.blocks,f.rtop.eventually (eventually_gt_atTop 0)] with i hi hp
  have hr : (0:ℝ) < R i := by positivity
  have hl := hr.trans_le (Nat.cast_le.mpr hi.2.1)
  simp only [D,Function.comp_apply]
  rw [show C S (R i)/R i*((R i:ℝ)/L (i+1)) = C S (R i)/L (i+1) by field_simp,
    ← sub_div,abs_div,abs_of_pos hl,abs_of_nonneg (sub_nonneg.mpr (step S hi.2.1).1)]
  exact div_le_div_of_nonneg_right hi.2.2.2 hl.le

theorem separated (h : Pattern S L R) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (r : Relative L R c) (g : Relative R (fun i => L (i+1)) 0) :
    Universal S 0 (1-c) ∧ Universal Sᶜ c 1 := by
  constructor
  · intro B hf hn
    obtain ⟨E,f⟩ := h.translate hf hn
    have l : Tendsto (fun i => D (S+B) (L i)) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [Function.comp_def] using g.add ((small E).comp (f.top.comp (tendsto_add_atTop_nat 1))))
      · filter_upwards with i using div_nonneg (bounds _ _).1 (Nat.cast_nonneg _)
      filter_upwards [f.blocks] with i hi
      rw [D,← add_div]
      exact div_le_div_of_nonneg_right (by linarith [hi.2.2.2,(bounds (S+B) (R i)).2]) (Nat.cast_nonneg _)
    exact f.pair le_rfl (by linarith) (by linarith) l (by simpa using f.finish r l)
  · intro B hf hn
    obtain ⟨E,f⟩ := h.compl.translate hf hn
    have u : Tendsto (fun i => D (Sᶜ+B) (L (i+1))) atTop (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa [Function.comp_def] using (tendsto_const_nhds (x:=(1:ℝ))).sub (g.add
          ((small E).comp f.rtop))) tendsto_const_nhds
      · filter_upwards [f.blocks,f.rtop.eventually (eventually_gt_atTop 0)] with i hi hp
        have h1 := (abs_le.mp (hi.2.2.1 _ hi.1 le_rfl)).1
        have h2 := (bounds (Sᶜ+B) (R i)).1
        rw [D,← add_div,le_div_iff₀ (by positivity : (0:ℝ)<L (i+1)),
          sub_mul,div_mul_cancel₀ _ (by positivity)]
        linarith
      filter_upwards [f.rtop.eventually (eventually_gt_atTop 0)] with i hp using (unitD _ hp).2
    have r' : Relative (fun i => L (i+1)) (fun i => R (i+1)) c :=
      r.comp (tendsto_add_atTop_nat 1)
    exact f.pair hc hc' le_rfl (by simpa using f.start r' u) u

end Sumsets
