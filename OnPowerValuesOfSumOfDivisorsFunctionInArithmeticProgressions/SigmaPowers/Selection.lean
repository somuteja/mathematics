module

public import SigmaPowers.Counting
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Subset selection with a prescribed cardinality class

Fourier inversion in the length coordinate separates the trivial character
from the others. Coprimality bounds every factor in each remaining product
strictly below two. The resulting linear threshold is uniform in the rank.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SigmaPowers
variable {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq ι]
variable {k t : ℕ} [NeZero t]

private lemma gap (hk : 0 < k) (hkt : k.Coprime t) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 2 ∧ ∀ (ψ : AddChar (ZMod t) ℂ), ψ ≠ 0 →
      ∀ z : ℂ, z ^ k = 1 → ‖z‖ = 1 → ‖1 + ψ 1 * z‖ ≤ c := by
  let R := (Polynomial.nthRoots k (1 : ℂ)).toFinset.filter (fun z => ‖z‖ = 1)
  let S := ((univ : Finset (AddChar (ZMod t) ℂ)).erase 0) ×ˢ R
  let F := fun p : AddChar (ZMod t) ℂ × ℂ => ‖1 + p.1 1 * p.2‖
  obtain ⟨c,hc,hm⟩ := (insert 0 (S.image F)).exists_max_image id (by simp)
  refine ⟨c, hm 0 (by simp), ?_, fun ψ hψ z hz hn => hm (F (ψ,z)) ?_⟩
  · rcases mem_insert.mp hc with rfl | hc
    · norm_num
    obtain ⟨⟨ψ,z⟩,hp,rfl⟩ := mem_image.mp hc
    obtain ⟨hψ,hz⟩ := mem_product.mp hp
    have hne : ψ 1 * z ≠ 1 := by
      intro he
      have h1 : ψ 1 ^ k = 1 := by
        have e := congrArg (· ^ k) he
        rwa [mul_pow, (Polynomial.mem_nthRoots hk).mp
          (Multiset.mem_toFinset.mp (mem_filter.mp hz).1), mul_one, one_pow] at e
      have h2 : ψ 1 ^ t = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
          AddChar.map_zero_eq_one]
      have heq := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h1)
        (orderOf_dvd_iff_pow_eq_one.mpr h2)
      rw [hkt.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at heq
      apply (mem_erase.mp hψ).1
      apply AddChar.ext
      intro a
      have e := ψ.map_nsmul_eq_pow a.val 1
      simpa [nsmul_eq_mul, ZMod.natCast_zmod_val, heq] using e
    have hn : ‖ψ 1 * z‖ = 1 := by rw [norm_mul, ψ.norm_apply, (mem_filter.mp hz).2, one_mul]
    suffices ∀ y : ℂ, y ≠ 1 → ‖y‖ = 1 → ‖1 + y‖ < 2 from this _ hne hn
    intro y hy h
    have he : ‖1 + y‖ ^ 2 + ‖y - 1‖ ^ 2 = 2 + 2 * ‖y‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    rw [h] at he
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))]
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr
      ⟨mem_erase.mpr ⟨hψ, mem_univ _⟩, mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hk).mpr hz), hn⟩⟩))

private lemma upper (f : ι → G) (hf : ∀ i, k • f i = 0) (s : Finset ι)
    {c : ℝ} (hc : 0 ≤ c) (hgap : ∀ (ψ : AddChar (ZMod t) ℂ), ψ ≠ 0 →
      ∀ z : ℂ, z ^ k = 1 → ‖z‖ = 1 → ‖1 + ψ 1 * z‖ ≤ c)
    (h : ∀ u ∈ zeros s f, (u.card : ZMod t) ≠ 1) :
    ((zeros s f).card : ℝ) ≤ t * c ^ s.card := by
  let F := fun ψ : AddChar (ZMod t) ℂ => ∑ u ∈ zeros s f, ψ ((u.card : ZMod t) - 1)
  have hsum : ∑ ψ : AddChar (ZMod t) ℂ, F ψ = 0 := by
    unfold F
    rw [sum_comm]
    exact sum_eq_zero fun u hu => AddChar.sum_apply_eq_zero_iff_ne_zero.mpr
      (sub_ne_zero.mpr (h u hu))
  have hbound (ψ : AddChar (ZMod t) ℂ) (hψ : ψ ≠ 0) : ‖F ψ‖ ≤ c ^ s.card := by
    have he : F ψ = (∑ u ∈ zeros s f, ∏ _i ∈ u, ψ 1) / ψ 1 := by
      simp only [F, AddChar.map_sub_eq_div, prod_const, sum_div]
      apply sum_congr rfl
      intro u _
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
    rw [he, norm_div, ψ.norm_apply, div_one]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card G by positivity)
    rw [← Complex.norm_natCast, ← norm_mul, ← expansion s f (fun _ => ψ 1)]
    calc
      _ ≤ ∑ _χ : AddChar G ℂ, c ^ s.card := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
        rw [norm_prod, ← prod_const]
        apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        exact hgap ψ hψ _ (by rw [← AddChar.map_nsmul_eq_pow, hf, AddChar.map_zero_eq_one])
          (χ.norm_apply _)
      _ = _ := by simp
  have he := sum_erase_add univ F (mem_univ 0)
  rw [hsum] at he
  replace he := eq_neg_of_add_eq_zero_left he
  calc
    _ = ‖∑ ψ ∈ univ.erase 0, F ψ‖ := by rw [he]; simp [F]
    _ ≤ ∑ _ψ ∈ (univ : Finset (AddChar (ZMod t) ℂ)).erase 0, c ^ s.card :=
      (norm_sum_le _ _).trans (sum_le_sum fun ψ hψ => hbound ψ (mem_erase.mp hψ).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc _)
      exact_mod_cast (card_erase_le.trans (by simp [ZMod.card]))

/-- A linear threshold for fixed exponent and length modulus. The input may have
repeated values. The indices, rather than the values, are selected without replacement. -/
theorem selection (hk : 0 < k) (hkt : k.Coprime t) :
    ∃ C : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (d : ℕ),
      Fintype.card G = k ^ d → ∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (f : ι → G),
      (∀ i, k • f i = 0) → C * (d + 1) ≤ s.card →
      ∃ u ⊆ s, u.Nonempty ∧ ∑ i ∈ u, f i = 0 ∧ u.card ≡ 1 [MOD t] := by
  have ht : 0 < t := NeZero.pos t
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let q := 1 - 1 / (k : ℝ)
  have hq : 0 ≤ q := sub_nonneg.mpr (div_le_self (by norm_num) hk')
  have hq' : q < 1 := sub_lt_self _ (by positivity)
  obtain ⟨D,hD⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / k by positivity) hq'
  rw [lt_div_iff₀ (by positivity)] at hD
  obtain ⟨c,hc,hc',hg⟩ := gap hk hkt
  let r := (2 - c) / 4
  have hr : 0 < r := by unfold r; linarith
  have hr' : r ≤ 1 := by unfold r; linarith
  let b := c * (1 + r) / 2
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b < 1 := by unfold b r; nlinarith
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < r ^ D / t by positivity) hb'
  rw [lt_div_iff₀ (by positivity)] at hL
  refine ⟨max D L, ?_⟩
  intro G _ _ d hd ι _ s f hf hs
  have hd' : q ^ (D * (d + 1)) * (Fintype.card G : ℝ) < 1 := by
    rw [hd, Nat.cast_pow, pow_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hk' (Nat.le_succ d)) (by positivity)) ?_
    rw [← mul_pow]
    exact pow_lt_one₀ (by positivity) hD (by omega)
  by_cases ht1 : t = 1
  · have hle := (Nat.mul_le_mul_right (d + 1) (le_max_left D L)).trans hs
    obtain ⟨u,hu,hn⟩ := zero_exists hk f hf s (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq'.le hle)
        (Nat.cast_nonneg _)) hd')
    exact ⟨u, (mem_zeros.mp hu).1, hn, (mem_zeros.mp hu).2, by simp [ht1, Nat.ModEq, Nat.mod_one]⟩
  by_contra! hn
  have hup := upper f hf s hc hg (by
    intro u hu he
    have hmod : u.card ≡ 1 [MOD t] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using he)
    have hne : u.Nonempty := by
      by_contra! hh
      rw [hh, card_empty] at hmod
      exact ht1 (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp hmod.symm))
    exact hn u (mem_zeros.mp hu).1 hne (mem_zeros.mp hu).2 hmod)
  have hlo := lower hk f hf s hd' hr hr'
  have hle := (Nat.mul_le_mul_right (d + 1) (le_max_right D L)).trans hs
  have hlt : b ^ s.card * t < r ^ (D * (d+1)) := by
    calc
      _ ≤ b ^ (L * (d+1)) * (t : ℝ) ^ (d+1) :=
        mul_le_mul (pow_le_pow_of_le_one hb hb'.le hle)
          (by simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast ht : (1 : ℝ) ≤ t) (show 1 ≤ d+1 by omega)) (by positivity) (by positivity)
      _ < _ := by
        rw [pow_mul, ← mul_pow, pow_mul]
        exact pow_lt_pow_left₀ hL (by positivity) (by omega)
  unfold b at hlt
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_pow] at hlt
  have hbad := hlo.trans (mul_le_mul_of_nonneg_right hup (by positivity))
  linarith

end SigmaPowers
