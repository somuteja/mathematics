import SumsetsII.Beatty
import SumsetsII.Normalize

/-! Lemma 2.5 and the equal-density case of Theorem 1. -/
noncomputable section
open Complements Complements.Paper Sumsets
open scoped Classical Pointwise
namespace SumsetsII

variable {a : ℝ} {h k : ℕ}

/-- Lemma 2.5, with both lower bounds on δ as in the preprint. -/
theorem lemma_2_5 (ha : 0 < a) (ha' : a < 1) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ δ < a/k ∧ h*a/(2*h*k-a*k) < δ ∧
      (h*a-h+a)/(a*k) < δ ∧ Irrational ((a-k*δ)/(h-a)) := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hk' : (0:ℝ) < k := by positivity
  have den : 0 < 2*h*k-a*k := by nlinarith
  let m := max (h*a/(2*h*k-a*k)) ((h*a-h+a)/(a*k))
  have hm : 0 < m := lt_of_lt_of_le (div_pos (by positivity) den) (le_max_left _ _)
  have hm' : m < a/k := by
    apply max_lt
    · rw [div_lt_div_iff₀ den hk']
      nlinarith [mul_pos (mul_pos ha hk') (show 0 < h-a by linarith)]
    · rw [div_lt_div_iff₀ (by positivity) hk']
      have h₁ : h*a-h+a < a^2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha'.ne)]
      nlinarith [mul_lt_mul_of_pos_right h₁ hk']
  have h₂ := (lt_div_iff₀ hk').mp hm'
  have h₃ : 0 < h-a := by linarith
  obtain ⟨β,hβ,hp,hu⟩ := exists_irrational_btwn
    (show 0 < (a-k*m)/(h-a) from div_pos (by linarith) h₃)
  let δ := (a-β*(h-a))/k
  have hδ : m < δ := (lt_div_iff₀ hk').mpr (by linarith [(lt_div_iff₀ h₃).mp hu])
  have he : (a-k*δ)/(h-a) = β := by unfold δ; field_simp; ring
  exact ⟨δ,hm.trans hδ,(div_lt_div_iff_of_pos_right hk').mpr
    (sub_lt_self _ (mul_pos hp h₃)),(le_max_left _ _).trans_lt hδ,
    (le_max_right _ _).trans_lt hδ,he.symm ▸ hβ⟩

/-- Write θ = 1 + t. When h = 0, Lemma 2.5 does not apply. Any irrational
θ strictly between 1 and 1/a works with δ = aθ/k. -/
theorem equal_parameters (ha : 0 < a) (ha' : a < 1) (h : ℕ) (hk : 1 ≤ k) :
    ∃ t δ : ℝ, Irrational (1+t) ∧ 0 < t ∧ 0 < δ ∧
      h*t+k*δ ≤ 1 ∧ h*t ≤ k*δ ∧ h*t+k*δ = a*(1+t) := by
  have hk' : (0:ℝ) < k := by positivity
  by_cases hz : h = 0
  · subst h
    obtain ⟨θ,hi,hθ,hθ'⟩ := exists_irrational_btwn ((one_lt_div ha).mpr ha')
    refine ⟨θ-1,a*θ/k,by simpa using hi,by linarith,by positivity,?_⟩
    rw [mul_div_cancel₀ _ hk'.ne', Nat.cast_zero,zero_mul,zero_add]
    exact ⟨by linarith [(lt_div_iff₀ ha).mp hθ'],by positivity,by ring⟩
  obtain ⟨δ,hδ,hu,hl,hl',hi⟩ := lemma_2_5 ha ha' (Nat.pos_of_ne_zero hz) hk
  let t := (a-k*δ)/(h-a)
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hd : 0 < (h:ℝ)-a := by linarith
  have ht : 0 < t := div_pos (by linarith [(lt_div_iff₀ hk').mp hu]) hd
  have hi' : Irrational (1+t) := by simpa using hi.ratCast_add 1
  have he : t*(h-a) = a-k*δ := div_mul_cancel₀ _ hd.ne'
  refine ⟨t,δ,hi',ht,hδ,?_,?_,by linarith⟩
  · apply le_of_mul_le_mul_right _ hd
    linarith [(div_lt_iff₀ (by positivity : 0 < a*k)).mp hl',
      congrArg (fun x : ℝ => h*x) he]
  · apply le_of_mul_le_mul_right _ hd
    linarith [(div_lt_iff₀ (by nlinarith : 0 < 2*h*k-a*k)).mp hl,
      congrArg (fun x : ℝ => h*x) he]

theorem equal (ha : 0 < a) (ha' : a < 1) (h : ℕ) (hk : 1 ≤ k) :
    ∃ A : Set ℕ, ∀ B : Set ℕ, Normal B h → Pair (k • A + B) a a := by
  obtain ⟨t,δ,hi,ht,hd,hu,hl,he⟩ := equal_parameters ha ha' h hk
  refine ⟨restricted (1+t) δ,fun B hB => ?_⟩
  have hb (b : ℕ) (h' : b ∈ B) : (b:ℝ)*t ≤ h*t :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB.bound h')) ht.le
  have parts (b : ℕ) (h' : b ∈ B) : term (1+t) b = b ∧ phase (1+t) b = b*t :=
    split_unique (by ring) (by positivity)
      (by linarith [hb b h',show 0 < (k:ℝ)*δ by positivity])
  have p₀ : phase (1+t) 0 = 0 := by simpa using (parts 0 hB.zero).2
  have ph := (parts h hB.last).2
  have eq : term (1+t) '' B = B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [(parts y hy).1]
    · exact fun hx => ⟨_,hx,(parts x hx).1⟩
  have H := lemma_2_4 hi (by linarith) hd hk hB.zero hB.last
    (fun b h' => by rw [p₀,ph]; exact ⟨phase_nonneg _ _,(parts b h').2.trans_le (hb b h')⟩)
    (by rwa [ph]) (by rwa [p₀,ph,zero_add])
  rw [eq,p₀,ph,sub_zero,he,mul_div_cancel_right₀ _ (by positivity)] at H
  exact (of_old H).pair

end SumsetsII
