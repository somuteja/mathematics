module

public import Polygonal.Eventual
public import Mathlib.Data.Set.Card

@[expose] public section
namespace Practical
open Nat Finset Filter

variable {s n q x d : ℕ}

/-- For the least prime p of m, the part of a*m supported below p
divides a. Stewart's inequality therefore gives p ≤ σ(a)+1. -/
lemma least_factor_bound {a m : ℕ} (ha : 0 < a) (hm : m ≠ 1)
    (h : IsPractical (a*m)) : m.minFac ≤ sigma a + 1 := by
  have hc : Coprime (prior (a*m) m.minFac) m := by
    apply Nat.coprime_of_dvd
    intro l hl hd hdm
    exact (prior_lt_prime hl hd).not_ge (minFac_le_of_dvd hl.two_le hdm)
  have hprior := hc.dvd_of_dvd_mul_right (prior_dvd h.1 m.minFac)
  have hcrit := (stewart_sierpinski h.1).mp h _ (minFac_prime hm)
    (dvd_mul_of_dvd_right (minFac_dvd m) a)
  exact hcrit.trans (Nat.add_le_add_right (sigma_mono ha hprior) _)

lemma practical_odd (hq : IsPractical q) (ho : ¬2 ∣ q) : q = 1 := by
  by_contra h
  have hle := least_factor_bound (by decide : 0 < 1) h (by simpa using hq)
  have h2 := (minFac_prime h).two_le
  rw [show sigma 1 = 1 by decide] at hle
  exact ho (by rw [show 2 = q.minFac by omega]; exact minFac_dvd _)

/-- Lemma 11. After removing the single factor of two, any remaining
least prime must be at least five, contradicting σ(2)+1 = 4. -/
theorem lemma_11 (hq : IsPractical q) (h3 : ¬3 ∣ q) (h4 : ¬4 ∣ q) : q = 1 ∨ q = 2 := by
  by_cases he : 2 ∣ q
  · obtain ⟨m,rfl⟩ := he
    by_cases h : m = 1
    · exact .inr (by simp [h])
    have hle := least_factor_bound (by decide : 0 < 2) h hq
    rw [show sigma 2 = 3 by decide] at hle
    have hp := minFac_prime h
    have hd := minFac_dvd m
    have h2 := hp.two_le
    have ho := hp.eq_two_or_odd
    rcases (by omega : m.minFac = 2 ∨ m.minFac = 3) with e|e
    · rw [e] at hd
      exact (h4 (mul_dvd_mul (dvd_refl 2) hd)).elim
    · rw [e] at hd
      exact (h3 (dvd_mul_of_dvd_right hd 2)).elim
  · exact .inl (practical_odd hq he)

lemma square_le_polygon (hs : 3 < s) (x : ℕ) : x^2 ≤ polygon s x := by
  have e : polygon 4 x = x^2 := by
    have h := twice_polygon (by decide : 3 < 4) x
    norm_num at h
    omega
  rw [← e]
  unfold polygon
  gcongr
  omega

lemma not_square_two (hd : d = 3 ∨ d = 4) (x : ℕ) : ¬x^2 ≡ 2 [MOD d] := by
  intro h
  have e := ((mod_modEq x d).pow 2).trans h
  rcases hd with rfl|rfl
  · exact (by decide : ∀ i : Fin 3, ¬i.val^2 ≡ 2 [MOD 3]) ⟨x%3,mod_lt _ (by decide)⟩ e
  · exact (by decide : ∀ i : Fin 4, ¬i.val^2 ≡ 2 [MOD 4]) ⟨x%4,mod_lt _ (by decide)⟩ e

/-- Complete the square modulo 12 using the negative linear term of Section 2.
For s = 0 mod 12 the polynomial is 1 - (x-1)², and for s = 4 it is x². -/
lemma omitted_class (hs : 3 < s) (hc : s ≡ 0 [MOD 12] ∨ s ≡ 4 [MOD 12]) :
    ∃ r : ℕ, r < 12 ∧ ∀ x d : ℕ, d = 3 ∨ d = 4 → ¬polygon s x ≡ r [MOD d] := by
  rcases hc with h|h
  · refine ⟨11,by decide,fun x d hd he => ?_⟩
    have hd' : d ∣ 12 := by rcases hd with rfl|rfl <;> decide
    have hx : ∃ y : ℕ, polygon s x + y^2 ≡ 1 [MOD 12] := by
      cases x with
      | zero => exact ⟨1,by simp [ModEq]⟩
      | succ k =>
        have ha : s-2 ≡ 10 [MOD 12] := by unfold ModEq at *; omega
        have e : polygon s (k+1) = (s-2)*triangular k + (k+1) := by
          simp [polygon,triangular,mul_comm (k+1) k]
        refine ⟨k,?_⟩
        rw [e]
        apply (((ha.mul_right (triangular k)).add_right (k+1)).add_right (k^2)).trans
        rw [show 10*triangular k+(k+1)+k^2 = 1+12*triangular k by
          nlinarith [twice_triangular k]]
        exact add_modEq_left_iff.mpr (dvd_mul_right ..)
    obtain ⟨y,hy⟩ := hx
    apply not_square_two hd y
    apply ModEq.add_left_cancel he
    exact (hy.of_dvd hd').trans (ModEq.of_dvd hd' (by decide : 1 ≡ 11+2 [MOD 12]))
  · refine ⟨2,by decide,fun x d hd he => ?_⟩
    have hd' : d ∣ 12 := by rcases hd with rfl|rfl <;> decide
    have ha : s-2 ≡ 4-2 [MOD 12] := by unfold ModEq at *; omega
    have e : polygon s x ≡ polygon 4 x [MOD 12] := (ha.mul_right _).add_right _
    have h4 := twice_polygon (by decide : 3 < 4) x
    norm_num at h4
    have eq : polygon 4 x = x^2 := by omega
    rw [eq] at e
    exact not_square_two hd x ((e.of_dvd hd').symm.trans he)

/-- Proposition 12(a). Above any cutoff, take 2T+1 members of the
progression below T². The two translates each have at most T values. -/
theorem proposition_12a (s : ℕ) (hs : 3 < s) (hc : s ≡ 0 [MOD 12] ∨ s ≡ 4 [MOD 12]) :
    {n : ℕ | 0 < n ∧ ¬ OneSum s n}.Infinite := by
  obtain ⟨r,hr,hmiss⟩ := omitted_class hs hc
  apply Set.infinite_of_forall_exists_gt
  intro N
  let T := N+48
  let f := fun i : ℕ => 12*(N+1+i)+r
  let L := (range (2*T+1)).image f
  let V := fun a : ℕ => (range T).image (fun x => a + polygon s x)
  by_contra! h
  have sub : L ⊆ V 1 ∪ V 2 := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have hi' := mem_range.mp hi
    have hgt : N < f i := by unfold f; omega
    have hsum : OneSum s (f i) := by
      by_contra hn
      exact hgt.not_ge (h (f i) ⟨by omega,hn⟩)
    obtain ⟨q,x,hq,he⟩ := hsum
    have hsmall : f i < T^2 := by
      unfold f
      unfold T at *
      nlinarith
    have hx : x ∈ range T := by
      rw [mem_range]
      by_contra! hl
      have hh := Nat.pow_le_pow_left hl 2
      have := square_le_polygon hs x
      omega
    have nd (d : ℕ) (hd : d = 3 ∨ d = 4) : ¬d ∣ q := by
      intro hq'
      have hd' : d ∣ 12 := by rcases hd with rfl|rfl <;> decide
      have hm : f i ≡ r [MOD 12] := add_modEq_right_iff.mpr (dvd_mul_right ..)
      rw [he] at hm
      exact hmiss x d hd ((add_modEq_right_iff.mpr hq').symm.trans (hm.of_dvd hd'))
    rcases lemma_11 hq (nd 3 (.inl rfl)) (nd 4 (.inr rfl)) with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨x,hx,he.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨x,hx,he.symm⟩)
  have hL : L.card = 2*T+1 := by
    unfold L
    rw [card_image_of_injective _ (show Function.Injective f by
      intro a b e; unfold f at e; omega),card_range]
  have hV (a : ℕ) : (V a).card ≤ T := card_image_le.trans (card_range T).le
  have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (hV 1) (hV 2)))
  omega

theorem infinitely_many_orders :
    {s : ℕ | 3 < s ∧ {n : ℕ | 0 < n ∧ ¬ OneSum s n}.Infinite}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  exact ⟨12*(N+1),⟨by omega,proposition_12a _ (by omega) (.inl (by simp [ModEq]))⟩,by omega⟩

def exceptions (s : ℕ) := {n : ℕ | 0 < n ∧ ¬TwoSum s n}

noncomputable def E (s : ℕ) := (exceptions s).ncard

lemma exceptions_finite (hs : 3 < s) : (exceptions s).Finite := by
  obtain ⟨N,_,hN⟩ := theorem_2 s hs
  exact (Set.finite_Iic N).subset fun n hn => le_of_not_gt fun h => hn.2 (hN n h)

/-- Below s the only possible summands are 0 and 1. -/
lemma small_polygon (hs : 3 < s) (h : polygon s x < s) : polygon s x ≤ 1 := by
  have h2 : polygon s 2 = s := by simp [polygon]; omega
  have hx : x < 2 := by
    by_contra! hx
    have := polygon_mono s hx
    omega
  rcases (by omega : x = 0 ∨ x = 1) with rfl|rfl <;> simp

lemma three_translates (hs : 3 < s) (hn : n ≤ s) (h : TwoSum s n) :
    ∃ q : ℕ, IsPractical q ∧ q ≤ n ∧ n ≤ q+2 := by
  obtain ⟨q,x,y,hq,he⟩ := h
  have := hq.1
  have hx := small_polygon (x := x) hs (by omega)
  have hy := small_polygon (x := y) hs (by omega)
  exact ⟨q,hq,by omega,by omega⟩

/-- A progression missed by all three translates, avoiding an appeal to
the asymptotic counting theorem for practical numbers. -/
lemma exception_eleven (hs : 3 < s) (hn : n ≤ s) (hr : n ≡ 11 [MOD 12]) :
    n ∈ exceptions s := by
  unfold ModEq at hr
  refine ⟨by omega,fun h => ?_⟩
  obtain ⟨q,hq,hl,hu⟩ := three_translates hs hn h
  by_cases he : 2 ∣ q
  · have := lemma_11 hq (by omega) (by omega)
    omega
  · have := practical_odd hq he
    omega

lemma lower_bound_E (hs : 3 < s) : s/12 ≤ E s := by
  let f := fun i : ℕ => 12*i+11
  have sub : ↑((range (s/12)).image f) ⊆ exceptions s := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have := mem_range.mp hi
    exact exception_eleven hs (by unfold f; omega) (by unfold f ModEq; omega)
  have h := Set.ncard_le_ncard sub (exceptions_finite hs)
  rwa [Set.ncard_coe_finset,card_image_of_injective _ (show Function.Injective f by
    intro a b e; unfold f at e; omega),card_range] at h

theorem proposition_12b : Tendsto E atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (12*b+4)] with s hs
  exact le_trans (by omega : b ≤ s/12) (lower_bound_E (by omega))

/-- Conjectures 13 and 14 are propositions only. Neither is assumed. -/
def Conjecture13 : Prop :=
  ∀ s : ℕ, 3 < s → ¬s ≡ 0 [MOD 12] → ¬s ≡ 4 [MOD 12] →
    ∃ N : ℕ, ∀ n : ℕ, N < n → OneSum s n

def Conjecture14 : Prop :=
  ∀ s ∈ ({4,5,6,7,8,10} : Finset ℕ), ∀ n : ℕ, 0 < n → TwoSum s n

/-- The two counterexamples after Conjecture 14. -/
theorem eleven_not_twoSum (h : 11 ≤ s) : ¬ TwoSum s 11 :=
  (exception_eleven (by omega : 3 < s) h .rfl).2

theorem twenty_three_not_twoSum : ¬ TwoSum 9 23 := by
  rintro ⟨q,x,y,hq,he⟩
  have small (t : ℕ) (ht : polygon 9 t ≤ 23) :
      polygon 9 t = 0 ∨ polygon 9 t = 1 ∨ polygon 9 t = 9 := by
    have h3 : polygon 9 3 = 24 := by decide
    have hl : t < 3 := by
      by_contra! h
      have := polygon_mono 9 h
      omega
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl|rfl|rfl <;> decide
  have hx := small x (by omega)
  have hy := small y (by omega)
  by_cases hv : 2 ∣ q
  · have := lemma_11 hq (by omega) (by omega)
    omega
  · have := practical_odd hq hv
    omega

end Practical
