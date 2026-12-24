import SumsetsII.Limits
import Sumsets.Density

/-! Subtracting the minimum of the finite shift set. -/
noncomputable section
open Filter Topology Finset Sumsets
open scoped Classical Pointwise
namespace SumsetsII

structure Normal (B : Set ℕ) (h : ℕ) : Prop where
  zero : 0 ∈ B
  last : h ∈ B
  bound : ∀ ⦃x⦄, x ∈ B → x ≤ h

theorem ratio_bounds (S : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (ratio S) ∧ IsBoundedUnder (· ≤ ·) atTop (ratio S) := by
  have hl : IsBoundedUnder (· ≥ ·) atTop (ratio S) :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n =>
      div_nonneg (bounds S _).1 (by positivity))
  have hu : IsBoundedUnder (· ≤ ·) atTop (ratio S) := by
    apply isBoundedUnder_of_eventually_le (a := 2)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [ratio, div_le_iff₀ (by positivity : (0:ℝ) < n)]
    have := (bounds S (n+1)).2
    rw [Nat.cast_succ] at this
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  exact ⟨hl,hu⟩

theorem translate {S : Set ℕ} {a b : ℝ} (h : Pair S a b) (m : ℕ) :
    Pair (S + {m}) a b := by
  let T := S + {m}
  have hc (n : ℕ) : C T (m+n) = C S n := by
    have hm (x : ℕ) : m+x ∈ T ↔ x ∈ S := by
      simp [T, Set.add_singleton, add_comm m x]
    have hz : C T m = 0 := by
      apply sum_eq_zero
      intro i hi
      apply ite_eq_right
      intro ht
      obtain ⟨j,_,t,ht,e⟩ := Set.mem_add.mp ht
      have : t = m := ht
      have := mem_range.mp hi
      omega
    unfold C at *
    rw [sum_range_add, hz, zero_add]
    exact sum_congr rfl fun x _ => by simp only [hm]
  let e := ratio T - ratio S
  have he : Tendsto e atTop (𝓝 0) := by
    apply approx (tendsto_const_nhds (x := (0:ℝ))) (small m)
    filter_upwards [eventually_gt_atTop 0] with n hn
    change |ratio T n - ratio S n - 0| ≤ _
    rw [sub_zero, ratio, ratio, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hs := step T (show n+1 ≤ m+(n+1) by omega)
    rw [hc, Nat.cast_add m] at hs
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨hl,hu⟩ := ratio_bounds S
  have ht := limits_add_zero hl hu he
  rw [show ratio S + e = ratio T from add_sub_cancel _ _] at ht
  exact ⟨ht.1.trans h.1, ht.2.trans h.2⟩

def offsets (B : Finset ℕ) (hne : B.Nonempty) : Set ℕ :=
  (fun x => x - B.min' hne) '' (B : Set ℕ)

theorem normalize_at {S : Set ℕ} {a b : ℝ} {h : ℕ}
    (B : Finset ℕ) (hne : B.Nonempty) (hd : B.max' hne - B.min' hne = h) :
    (Normal (offsets B hne) h → Pair (S + offsets B hne) a b) →
    Pair (S + (B : Set ℕ)) a b := by
  intro H
  let m := B.min' hne
  let U := (fun x => x - m) '' (B : Set ℕ)
  have hn : Normal U h := by
    refine ⟨⟨m,B.min'_mem hne,Nat.sub_self _⟩,⟨_,B.max'_mem hne,hd⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (Nat.sub_le_sub_right (B.le_max' x hx) m).trans hd.le
  have eq : U + {m} = (B : Set ℕ) := by
    rw [Set.add_singleton]
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      simpa only [Nat.sub_add_cancel (B.min'_le y hy),m] using hy
    · exact fun hx => ⟨x-m,⟨x,hx,rfl⟩,Nat.sub_add_cancel (B.min'_le x hx)⟩
  have ht : Pair (S + U + {m}) a b := translate (H hn) m
  rwa [add_assoc,eq] at ht

theorem normalize {S : Set ℕ} {a b : ℝ} {h : ℕ}
    (H : ∀ B : Set ℕ, Normal B h → Pair (S+B) a b)
    (B : Finset ℕ) (hne : B.Nonempty) (hd : B.max' hne - B.min' hne = h) :
    Pair (S + (B : Set ℕ)) a b :=
  normalize_at B hne hd (H _)

end SumsetsII
