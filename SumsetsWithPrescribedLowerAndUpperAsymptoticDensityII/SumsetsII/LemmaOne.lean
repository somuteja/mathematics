import SumsetsII.Blocks

/-! The endpoint shifts alone cover every residue exactly when the
two runs overlap or are adjacent. This condition can be imposed when
choosing p in Theorem 1. -/
noncomputable section
open Finset Sumsets
open scoped Classical Pointwise
namespace SumsetsII

variable {α β : ℝ} {q p k h w : ℕ} {B : Set ℕ}

/-- Lemma 2.1 with the original hypotheses and the exact multiplier
|[0,k(p−1)] + (B − min B)|. No residue can reach q. -/
theorem lemma_2_1_general (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : k*(p-1)+h+1 ≤ q)
    (hb : 2 < β) (ha : k*β < α)
    (B : Finset ℕ) (hne : B.Nonempty) (hd : B.max' hne - B.min' hne = h) :
    let m := width (pattern (k*(p-1)) (offsets B hne)) q
    Pair (k • blocks α β p q 1 + (B : Set ℕ))
      ((k*β-1)*m/((α-1)*q)) (α*(k*β-1)*m/((α-1)*(k*β)*q)) := by
  apply normalize_at B hne hd
  intro hn
  have H := block_formula (t:=p-1) hk hq hb ha hn
  rwa [Nat.sub_add_cancel hp] at H

theorem width_of_overlap (hn : Normal B h) (hov : h ≤ w+1) (hq : w+h+1 ≤ q) :
    width (pattern w B) q = w+h+1 := by
  unfold width
  suffices (range q).filter (· ∈ pattern w B) = range (w+h+1) by rw [this,card_range]
  ext x
  rw [mem_filter,mem_range,mem_range]
  constructor
  · rintro ⟨_,hx⟩
    obtain ⟨y,hy,b,hb,rfl⟩ := Set.mem_add.mp hx
    have := hn.bound hb
    change y ≤ w at hy
    omega
  intro hx
  refine ⟨by omega,?_⟩
  by_cases hl : x ≤ w
  · exact Set.mem_add.mpr ⟨x,hl,0,hn.zero,by simp⟩
  exact Set.mem_add.mpr ⟨x-h,show x-h ≤ w by omega,h,hn.last,by omega⟩

theorem normalized_lemma_2_1 (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : k*(p-1)+h+1 ≤ q)
    (hov : h ≤ k*(p-1)+1) (hb : 2 < β) (ha : k*β < α) (hn : Normal B h) :
    Pair (k • blocks α β p q 1 + B)
      ((k*β-1)*(↑(k*(p-1)+h+1):ℝ)/((α-1)*q))
      (α*(k*β-1)*(↑(k*(p-1)+h+1):ℝ)/((α-1)*(k*β)*q)) := by
  have H := block_formula (t:=p-1) hk hq hb ha hn
  rw [Nat.sub_add_cancel hp,width_of_overlap hn hov hq] at H
  exact H

/-- Lemma 2.1 corrected by h ≤ k(p−1)+1. -/
theorem lemma_2_1 (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : k*(p-1)+h+1 ≤ q)
    (hov : h ≤ k*(p-1)+1) (hb : 2 < β) (ha : k*β < α)
    (B : Finset ℕ) (hne : B.Nonempty) (hd : B.max' hne - B.min' hne = h) :
    Pair (k • blocks α β p q 1 + (B : Set ℕ))
      ((k*β-1)*(↑(k*(p-1)+h+1):ℝ)/((α-1)*q))
      (α*(k*β-1)*(↑(k*(p-1)+h+1):ℝ)/((α-1)*(k*β)*q)) :=
  normalize (fun _ => normalized_lemma_2_1 hk hp hq hov hb ha) B hne hd

/-- For p = 1 and shifts 0 and 2, residue 1 is absent in every period. -/
theorem counterexample_densities :
    Pair ((2:ℕ) • blocks 7 3 1 3 1 + ({0,2} : Set ℕ)) (5/9) (35/54) := by
  have hn : Normal ({0,2} : Set ℕ) 2 := by
    refine ⟨by simp,by simp,?_⟩
    simp
  have hw : width (pattern (2*(1-1)) {0,2}) 3 = 2 := by
    have eq : pattern (2*(1-1)) {0,2} = ({0,2} : Set ℕ) := by
      rw [pattern,show 2*(1-1) = (0:ℕ) by decide,show Set.Iic (0:ℕ) = 0 by ext; simp,zero_add]
    rw [eq,width,← show ({0,2} : Finset ℕ).card = 2 by decide]
    congr 1
    ext x
    simp
    omega
  have H := block_formula (t:=1-1) (q:=3) (k:=2) (α:=7) (β:=3)
    (by decide) (by decide) (by norm_num) (by norm_num) hn
  rw [hw] at H
  norm_num at H ⊢
  exact H

/-- Refutation of the unrestricted universal assertion printed as Lemma 2.1. -/
theorem lemma_2_1_as_printed_false :
    ¬ (∀ (k p q h : ℕ) (α β : ℝ), 2 ≤ k → 1 ≤ p → k*(p-1)+h+1 ≤ q →
       2 < β → k*β < α → ∀ (B : Finset ℕ) (hne : B.Nonempty),
       B.max' hne - B.min' hne = h →
       Pair (k • blocks α β p q 1 + (B : Set ℕ))
         ((k*β-1)*(↑(k*(p-1)+h+1):ℝ)/((α-1)*q))
         (α*(k*β-1)*(↑(k*(p-1)+h+1):ℝ)/((α-1)*(k*β)*q))) := by
  intro H
  have h := (H 2 1 3 2 7 3 (by decide) (by decide) (by decide) (by norm_num)
    (by norm_num) {0,2} (by simp) (by decide)).1
  have e := counterexample_densities.1
  simp only [coe_insert,coe_singleton] at h
  rw [e] at h
  norm_num at h

end SumsetsII
