module

public import SigmaPowers.Products
public import SigmaPowers.Subgroup

/-!
# Lemma 3 with the stated numerical threshold

For t > 1 use Lemma 2 on the exponent vector augmented by 1 modulo t.
At t = 1 a representation of the identity could be empty. Use character
elimination there to obtain an explicitly nonempty selection.
-/

@[expose] public section
open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Omega Classical
namespace SigmaPowers

private lemma trivial_modulus {k n d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hs : threshold k (d * Ω k) ≤ n) :
    (1 - 1 / (k : ℝ)) ^ n * (k : ℝ) ^ d < 1 := by
  have hk' : 0 < k := by omega
  have hΩ : 0 < Ω k := cardFactors_pos_iff_one_lt.mpr hk
  have hn := Nat.ceil_le.mp hs
  have h1 : k < 3 * k * (d * Ω k) :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right (3*k) (Nat.mul_pos hd hΩ))
  have hh : (k : ℝ) * d * log k < n := by
    have hle : k*d ≤ 5*k^2*(d*Ω k) := by
      rw [show 5*k^2*(d*Ω k) = (k*d)*(5*k*Ω k) by ring]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    apply lt_of_lt_of_le _ hn
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by exact_mod_cast hle)
      (Real.log_lt_log (by positivity) (by exact_mod_cast h1)) (Real.log_natCast_nonneg _)
      (by positivity)
  have hq : 0 ≤ 1 - 1 / (k : ℝ) :=
    sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast hk'))
  have hle : 1 - 1 / (k : ℝ) ≤ exp (-(1 / (k : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hle n)
    (by positivity : 0 ≤ (k : ℝ)^d)) ?_
  rw [← Real.exp_natCast_mul, show (k : ℝ)^d = exp (d * log k) by
        rw [Real.exp_natCast_mul, Real.exp_log (by positivity)],
      ← Real.exp_add, Real.exp_lt_one_iff]
  field_simp
  linarith

private lemma explicit_selection {G : Type} [AddCommGroup G] [Fintype G]
    {k t d : ℕ} (hk : 2 ≤ k) (ht : 0 < t) (hd : 0 < d)
    (hkt : k.Coprime t) (hcard : Fintype.card G = k ^ d)
    (hkill : ∀ x : G, k • x = 0)
    (A : Finset ℕ) (f : ℕ → G)
    (hs : threshold (k*t) (d * Ω k + Ω t) ≤ A.card) :
    ∃ u ⊆ A, u.Nonempty ∧ u.card ≡ 1 [MOD t] ∧ ∑ i ∈ u, f i = 0 := by
  have hk' : 0 < k := by omega
  by_cases ht1 : t = 1
  · subst t
    simp only [mul_one,cardFactors_one,add_zero] at hs
    obtain ⟨u,hu,hne⟩ := zero_exists hk' f (fun i => hkill _) A
      (by rw [hcard,Nat.cast_pow]; exact trivial_modulus hk hd hs)
    exact ⟨u,(mem_zeros.mp hu).1,hne,by simp [Nat.ModEq,Nat.mod_one],(mem_zeros.mp hu).2⟩
  let : NeZero t := ⟨ht.ne'⟩
  let e (i : ℕ) : G × ZMod t := (f i,1)
  have hne (i) (_ : i ∈ A) : e i ≠ 0 := by
    intro he
    have h : (1 : ZMod t) = 0 := congrArg Prod.snd he
    exact ht1 (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 t).mp (by simpa using h)))
  have hc : Nat.card (G × ZMod t) = k^d*t := by
    simp [Nat.card_eq_fintype_card,hcard,ZMod.card]
  have hG : 1 < Nat.card (G × ZMod t) := by
    rw [hc]
    exact (Nat.one_lt_pow hd.ne' hk).trans_le (Nat.le_mul_of_pos_right _ ht)
  have he (x : G × ZMod t) : (k*t) • x = 0 := by
    ext
    · change (k*t) • x.1 = 0
      rw [mul_smul, hkill]
    · change (k*t) • x.2 = 0
      rw [mul_smul,nsmul_eq_mul t,ZMod.natCast_self,zero_mul,smul_zero]
  rw [← cardFactors_pow, ← cardFactors_mul (pow_ne_zero d hk'.ne') ht.ne', ← hc] at hs
  obtain ⟨H,hH,hall⟩ := lemma2 (Nat.mul_pos hk' ht) hG he A e hne hs
  obtain ⟨x,hx,hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hH)
  obtain ⟨v,_,hv,hvx⟩ := hall x hx
  have hvne : v.Nonempty := by
    by_contra! hem
    simp [hem] at hvx
    exact hx0 (by simp [← hvx])
  obtain ⟨i,hi⟩ := hvne
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hkt 0 1
  have heq : r • e i = (0,1) := by
    obtain ⟨l,hl⟩ := Nat.modEq_zero_iff_dvd.mp hr
    unfold e
    rw [Prod.smul_mk, nsmul_eq_mul r (1 : ZMod t),mul_one,
      (show (r : ZMod t) = 1 by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr'),
      hl,mul_smul,hkill]
  obtain ⟨u,hu,_,hsum⟩ := hall (0,1) (heq ▸ H.nsmul_mem (hv i hi) r)
  have hmod : u.card ≡ 1 [MOD t] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Prod.snd_sum,e] using congrArg Prod.snd hsum
  refine ⟨u,hu,?_,hmod,?_⟩
  · by_contra! hem
    rw [hem,card_empty] at hmod
    exact ht1 (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp hmod.symm))
  · simpa [Prod.fst_sum,e] using congrArg Prod.fst hsum

/-- Lemma 3 for a finite set of positive integers, with exactly the paper's ceiling.
The support set S may even contain redundant coordinates. -/
theorem lemma3 {k t : ℕ} (hk : 2 ≤ k) (ht : 0 < t) (hkt : k.Coprime t)
    (S A : Finset ℕ) (hS : S.Nonempty)
    (hw : ∀ i ∈ A, 0 < i ∧ i.primeFactors ⊆ S)
    (hs : threshold (k*t) (S.card * Ω k + Ω t) ≤ A.card) :
    ∃ u ⊆ A, u.Nonempty ∧ u.card ≡ 1 [MOD t] ∧
      ∃ y : ℕ, 0 < y ∧ ∏ i ∈ u, i = y ^ k := by
  let : NeZero k := ⟨by omega⟩
  have hkill (x : S → ZMod k) : k • x = 0 := by
    funext p
    simp [Pi.smul_apply,nsmul_eq_mul]
  obtain ⟨u,hu,hne,hl,hz⟩ := explicit_selection hk ht (card_pos.mpr hS) hkt
    (by simp [ZMod.card]) hkill A (coordinates k S id) hs
  exact ⟨u,hu,hne,hl,power_of_zero_sum (w := id) hw hu hz⟩

end SigmaPowers
