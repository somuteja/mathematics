import Sumsets.LemmaOne

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

def bands (L R : ℕ → ℕ) : Set ℕ := {x | ∃ i ≥ 1, L i ≤ x ∧ x < R i}

def Universal (A : Set ℕ) (a b : ℝ) :=
  ∀ B : Set ℕ, B.Finite → B.Nonempty → Pair (A+B) a b

structure Pattern (A : Set ℕ) (L R : ℕ → ℕ) : Prop where
  top : Tendsto L atTop atTop
  pieces : ∀ᶠ i in atTop, L i ≤ R i ∧ R i ≤ L (i+1) ∧
    (∀ x, L i ≤ x → x < R i → x ∈ A) ∧
    (∀ x, R i ≤ x → x < L (i+1) → x ∉ A)

variable {A B : Set ℕ} {L R : ℕ → ℕ}

theorem pattern (ht : Tendsto L atTop atTop) (hl : Monotone L) (hr : Monotone R)
    (h : ∀ᶠ i in atTop, L i ≤ R i ∧ R i ≤ L (i+1)) : Pattern (bands L R) L R := by
  refine ⟨ht,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi hi'
  refine ⟨hi.1,hi.2,fun x hx hy => ⟨i,hi',hx,hy⟩,?_⟩
  rintro x hx hy ⟨j,_,l,r⟩
  rcases le_or_gt j i with he|he
  · exact (not_lt_of_ge (le_trans (hr he) hx)) r
  · exact (not_lt_of_ge (le_trans (hl he) l)) hy

theorem Pattern.compl (h : Pattern A L R) : Pattern Aᶜ R (fun i => L (i+1)) := by
  refine ⟨tendsto_atTop_mono' _ (h.pieces.mono fun _ hi => hi.1) h.top,?_⟩
  filter_upwards [h.pieces,(tendsto_add_atTop_nat 1).eventually h.pieces] with i hi hj
  exact ⟨hi.2.1,hj.1,hi.2.2.2,fun x hx hy hn => hn (hj.2.2.1 x hx hy)⟩

/-- Bounded shifts change only boundary strips of width at most max B. -/
theorem Pattern.translate (h : Pattern A L R) (hf : B.Finite) (hne : B.Nonempty) :
    ∃ E, Flow (A+B) L R 1 E := by
  obtain ⟨M,hM⟩ := hf.bddAbove
  obtain ⟨b,hb⟩ := hne
  have hbm := hM hb
  have he : Flow (A+B) L R ((↑(1:ℕ):ℝ)/↑(1:ℕ)) (2*M+2*(↑(1:ℕ):ℝ)) := by
    apply flow_of (M:=M) (p:=1) (q:=1) le_rfl (by decide) h.top
    filter_upwards [h.pieces] with i hi
    refine ⟨hi.1,hi.2.1,?_,?_⟩
    · intro x hx hy
      exact ⟨fun _ => Nat.mod_lt _ (by decide),fun _ => Set.mem_add.mpr
        ⟨x-b,hi.2.2.1 _ (by omega) (by omega),b,hb,by omega⟩⟩
    · intro x hx hy hu
      obtain ⟨y,hy',z,hz,rfl⟩ := Set.mem_add.mp hu
      have := hM hz
      exact hi.2.2.2 y (by omega) (by omega) hy'
  exact ⟨_,by simpa using he⟩

theorem geometric_translates {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ A, Universal A a b := by
  let α := (1-a)*b/((1-b)*a)
  let β := (1-a)/(1-b)
  have h1 := sub_pos.mpr hb
  have h2 := sub_pos.mpr (hab.trans hb)
  have hβ : 1 < β := (one_lt_div h1).mpr (by linarith)
  have hα : β < α := by unfold α β; field_simp; exact hab
  have ht := hβ.trans hα
  have h : Pattern (bands (left α) (right α β)) (left α) (right α β) := by
    apply pattern (left_top ht) _ _ (Eventually.of_forall (endpoints hβ hα))
    · exact fun _ _ he => Nat.ceil_mono (pow_le_pow_right₀ ht.le he)
    · intro i j hij
      exact Nat.succ_le_succ (Nat.floor_mono (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ht.le hij) (by linarith)))
  refine ⟨bands (left α) (right α β),fun B hf hn => ?_⟩
  obtain ⟨E,f⟩ := h.translate hf hn
  apply geometric hβ hα f ha.le hab.le hb.le
  · unfold α β; field_simp
  · unfold β; field_simp; ring

end Sumsets
