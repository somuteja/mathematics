import Sumsets.Density

/-! The density in a nearly periodic block rises from a to b.
Between successive blocks it falls back to a. -/
noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

variable {L R : ℕ → ℕ} {S : Set ℕ} {a b d E : ℝ}

structure Flow (S : Set ℕ) (L R : ℕ → ℕ) (d E : ℝ) : Prop where
  top : Tendsto L atTop atTop
  err : 0 ≤ E
  blocks : ∀ᶠ i in atTop, L i ≤ R i ∧ R i ≤ L (i+1) ∧
    (∀ n, L i ≤ n → n ≤ R i →
      |C S n - C S (L i) - d * (n - (L i : ℝ))| ≤ E) ∧
    C S (L (i+1)) - C S (R i) ≤ E

theorem locate (ht : Tendsto L atTop atTop) {i n : ℕ} (hn : L i ≤ n) :
    ∃ j ≥ i, L j ≤ n ∧ n < L (j+1) := by
  have hex : ∃ m, i < m ∧ n < L m :=
    ((eventually_gt_atTop i).and (ht.eventually (eventually_gt_atTop n))).exists
  obtain ⟨hi,hu⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex - 1, by omega, ?_, by rwa [Nat.sub_add_cancel (by omega)]⟩
  by_cases e : Nat.find hex - 1 = i
  · rwa [e]
  exact le_of_not_gt fun h => Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex)
    ⟨by omega,h⟩

theorem Flow.rtop (f : Flow S L R d E) : Tendsto R atTop atTop :=
  tendsto_atTop_mono' _ (f.blocks.mono fun _ h => h.1) f.top

theorem Flow.pair (f : Flow S L R d E) (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ d)
    (l : Tendsto (fun i => D S (L i)) atTop (𝓝 a))
    (u : Tendsto (fun i => D S (R i)) atTop (𝓝 b)) : Pair S a b := by
  have hall (x y : ℝ) (hx : x < a) (hy : b < y) :
      ∀ᶠ n in atTop, x < D S n ∧ D S n < y := by
    obtain ⟨v,hv,hv'⟩ := exists_between hx
    obtain ⟨w,hw,hw'⟩ := exists_between hy
    have he := (small E).comp f.top
    obtain ⟨I,hI⟩ := eventually_atTop.mp <| f.blocks.and <|
      (f.top.eventually (eventually_gt_atTop 0)).and <| (l.eventually_const_lt hv').and <|
      (l.eventually_lt_const (show a < w by linarith)).and <| (u.eventually_lt_const hw).and <| (he.eventually_lt_const (sub_pos.mpr hv)).and
        (he.eventually_lt_const (show 0 < (y-w)/2 by linarith))
    filter_upwards [eventually_ge_atTop (L I)] with n hn
    obtain ⟨i,hi,hl,hr⟩ := locate f.top hn
    obtain ⟨⟨leR,_,hC,hG⟩,hp,hlow,huL,hup,he₁,he₂⟩ := hI i hi
    obtain ⟨_,hp',hlow',_⟩ := hI (i+1) (by omega)
    have p : (0:ℝ) < L i := by positivity
    have pr : (0:ℝ) < R i := p.trans_le (Nat.cast_le.mpr leR)
    have pn : (0:ℝ) < n := p.trans_le (Nat.cast_le.mpr hl)
    have h1 := (lt_div_iff₀ p).mp hlow
    have h2 := (div_lt_iff₀ pr).mp hup
    have h3 := (lt_div_iff₀ (show (0:ℝ) < L (i+1) by positivity)).mp hlow'
    have e1 := (div_lt_iff₀ p).mp he₁
    have e2 := (div_lt_iff₀ p).mp he₂
    have nl : (L i : ℝ) ≤ n := by exact_mod_cast hl
    have nr : (n : ℝ) < L (i+1) := by exact_mod_cast hr
    have lr : (L i : ℝ) ≤ R i := by exact_mod_cast leR
    rw [D, lt_div_iff₀ pn, div_lt_iff₀ pn]
    by_cases h : n ≤ R i
    · have hnR : (n : ℝ) ≤ R i := by exact_mod_cast h
      obtain ⟨c1,c2⟩ := abs_le.mp (hC n hl h)
      have c3 := (abs_le.mp (hC _ leR le_rfl)).1
      constructor
      · linarith only [h1,e1,c1,mul_nonneg (sub_nonneg.mpr (show x ≤ d by linarith)) (sub_nonneg.mpr nl)]
      · by_cases hd : d ≤ w
        · have hL := (div_lt_iff₀ p).mp huL
          linarith only [hL,e2,c2,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr nl), mul_nonneg (sub_nonneg.mpr hw'.le) (sub_nonneg.mpr nl), mul_nonneg (sub_nonneg.mpr hw'.le) p.le]
        linarith only [c2,c3,h2,e2,mul_nonneg (sub_nonneg.mpr hw'.le) (sub_nonneg.mpr nl),mul_nonneg (sub_nonneg.mpr (le_of_not_ge hd)) (sub_nonneg.mpr hnR)]
    · have hRn : R i ≤ n := by omega
      have rn : (R i : ℝ) ≤ n := by exact_mod_cast hRn
      have c1 := (step S hRn).1
      have c2 := (step S hr.le).1
      constructor
      · by_cases hneg : v < 0
        · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (hv.trans hneg) pn) (bounds S n).1
        linarith only [hG,c1,e1,h3,mul_le_mul_of_nonneg_left nr.le (le_of_not_gt hneg),mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr nl)]
      · linarith only [hG,c2,h2,e2,mul_nonneg (sub_nonneg.mpr hw'.le) (sub_nonneg.mpr lr),mul_nonneg (sub_nonneg.mpr hw'.le) p.le,mul_le_mul_of_nonneg_left rn (show 0 ≤ y by linarith)]
  apply pair_of
  · intro x hx
    exact (hall x (b+1) hx (by linarith)).mono fun _ h => h.1
  · intro x hx
    exact (hall (a-1) x (by linarith) hx).mono fun _ h => h.2
  · intro x hx N
    obtain ⟨i,hi,he⟩ := ((f.top.eventually (eventually_ge_atTop N)).and (l.eventually_lt_const hx)).exists
    exact ⟨_,hi,he⟩
  · intro x hx N
    obtain ⟨i,hi,he⟩ := ((f.rtop.eventually (eventually_ge_atTop N)).and (u.eventually_const_lt hx)).exists
    exact ⟨_,hi,he⟩

end Sumsets
