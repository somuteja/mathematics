module

public import Results.Squares

@[expose] public section

namespace Practical
open Nat Finset

variable {m P x t : ℕ}

/-- If every divisor up to the first gap divides t, practical P must itself
divide t. This is the small-prime obstruction in the proof of Theorem 3.3. -/
lemma small_divisors (hp : IsPractical P) (ht : 0 < t) (hs : sigma t < 2*t)
    (hd : ∀ d : ℕ, d ∣ P → d ≤ 2*t → d ∣ t) : P ∣ t := by
  rcases le_or_gt P (2*t) with hl|hl
  · exact hd P (dvd_refl _) hl
  obtain ⟨s,hsub,he⟩ := hp.2 (2*t) (by omega) hl.le
  have h : s ⊆ t.divisors := by
    intro d hds
    have hle : d ≤ ∑ i ∈ s, i := single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hds
    exact mem_divisors.mpr ⟨hd d (dvd_of_mem_divisors (hsub hds)) (by omega),ht.ne'⟩
  have hsum : ∑ i ∈ s, i ≤ sigma t := sum_le_sum_of_subset h
  omega

private lemma exclude (he : m = x^2 + P) {d r : ℕ} (hd : 0 < d)
    (hm : m % d = r) (h : ∀ i : Fin d, i.val^2 % d ≠ r) : ¬d ∣ P := by
  intro hp
  have hh : x^2 + P ≡ x^2 [MOD d] := add_modEq_left_iff.mpr hp
  exact h ⟨x%d,mod_lt x hd⟩ (show (x%d)^2 % d = r from
    Eq.trans (((mod_modEq x d).pow 2).trans hh.symm) (by rwa [← he]))

/-- The prime exclusions leave 1, 2, 4 and 8 as possible exceptional
practical numbers. One extra CRT condition excludes all four. -/
private lemma exclude_powers (he : m = x^2 + P) (hm : m % 19 = 16)
    (hd : P ∣ 8) : False := by
  have hh : ∀ i : Fin 19, ∀ d : Fin 9, d.val ∣ 8 → (i.val^2 + d.val) % 19 ≠ 16 := by decide
  have hP := le_of_dvd (by decide : 0 < 8) hd
  apply hh ⟨x%19,mod_lt x (by decide)⟩ ⟨P,by omega⟩ hd
  change ((x%19)^2+P)%19 = 16
  exact Eq.trans (((mod_modEq x 19).pow 2).add_right P) (by rwa [← he])

/-- Classes 2, 3, 6, 7. -/
lemma obstruct_two (h4 : m%4 = 2 ∨ m%4 = 3) (h3 : m%3 = 2) (h19 : m%19 = 16) :
    ¬ SquarePlusPractical m := by
  rintro ⟨x,P,hp,he⟩
  have n3 := exclude he (by decide) h3 (by decide)
  have n4 : ¬ 4 ∣ P := by
    rcases h4 with h|h <;> exact exclude he (by decide) h (by decide)
  apply exclude_powers he h19
  apply Dvd.dvd.trans (b := 2) _ (by decide)
  apply small_divisors hp (by decide) (by decide)
  intro d h hle
  have check : ∀ i : Fin 5, ¬3 ∣ i.val → ¬4 ∣ i.val → i.val ∣ 2 := by decide
  exact check ⟨d,by omega⟩ (fun e => n3 (e.trans h)) (fun e => n4 (e.trans h))

/-- Class 5. -/
lemma obstruct_four (h8 : m%8 = 5) (h3 : m%3 = 2) (h5 : m%5 = 2)
    (h7 : m%7 = 6) (h19 : m%19 = 16) : ¬ SquarePlusPractical m := by
  rintro ⟨x,P,hp,he⟩
  have n3 := exclude he (by decide) h3 (by decide)
  have n5 := exclude he (by decide) h5 (by decide)
  have n7 := exclude he (by decide) h7 (by decide)
  have n8 := exclude he (by decide) h8 (by decide)
  apply exclude_powers he h19
  apply Dvd.dvd.trans (b := 4) _ (by decide)
  apply small_divisors hp (by decide) (by decide)
  intro d h hle
  have check : ∀ i : Fin 9, ¬3 ∣ i.val → ¬5 ∣ i.val → ¬7 ∣ i.val → ¬8 ∣ i.val →
      i.val ∣ 4 := by decide
  exact check ⟨d,by omega⟩ (fun e => n3 (e.trans h)) (fun e => n5 (e.trans h))
    (fun e => n7 (e.trans h)) (fun e => n8 (e.trans h))

set_option synthInstance.maxSize 512 in
/-- Classes 0 and 4. -/
lemma obstruct_eight (h16 : m%16 = 8 ∨ m%16 = 12) (h3 : m%3 = 2)
    (h5 : m%5 = 2) (h7 : m%7 = 6) (h11 : m%11 = 10) (h13 : m%13 = 2)
    (h19 : m%19 = 16) : ¬ SquarePlusPractical m := by
  rintro ⟨x,P,hp,he⟩
  have n3 := exclude he (by decide) h3 (by decide)
  have n5 := exclude he (by decide) h5 (by decide)
  have n7 := exclude he (by decide) h7 (by decide)
  have n11 := exclude he (by decide) h11 (by decide)
  have n13 := exclude he (by decide) h13 (by decide)
  have n16 : ¬16 ∣ P := by
    rcases h16 with h|h <;> exact exclude he (by decide) h (by decide)
  apply exclude_powers he h19
  apply small_divisors hp (by decide) (by decide)
  intro d h hle
  have check : ∀ i : Fin 17, ¬3 ∣ i.val → ¬5 ∣ i.val → ¬7 ∣ i.val → ¬11 ∣ i.val →
      ¬13 ∣ i.val → ¬16 ∣ i.val → i.val ∣ 8 := by decide
  exact check ⟨d,by omega⟩ (fun e => n3 (e.trans h)) (fun e => n5 (e.trans h))
    (fun e => n7 (e.trans h)) (fun e => n11 (e.trans h)) (fun e => n13 (e.trans h))
    (fun e => n16 (e.trans h))

end Practical
