module

public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat
public import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Finding more shifted primes than prime coordinates

Choose a fixed modulus M coprime to a with M/φ(M) arbitrarily large.
In addition to the given progression impose M ∣ p+1. Then the prime
divisors of p+1 are at most 2x/M for large x. The prime number theorem
in fixed progressions makes the ratio of the two counts arbitrarily large.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace SigmaPowers

private lemma prime_sum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    1 + ∑ p ∈ s, (1 : ℝ) / p ≤
      ((∏ p ∈ s, p : ℕ) : ℝ) / (∏ p ∈ s, p : ℕ).totient := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self ..)
    have ht (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes h (ht q hq)).mpr (by rintro rfl; contradiction)
    specialize ih ht
    have hp' : (1 : ℝ) < p := by exact_mod_cast h.one_lt
    have hi : 1 + 1 / (p : ℝ) ≤ p / ((p : ℝ) - 1) := by
      have : (0 : ℝ) < p - 1 := by linarith
      field_simp
      linarith
    rw [sum_insert hp, prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime h,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h.one_lt.le, Nat.cast_one, ← div_mul_div_comm]
    refine le_trans ?_ (mul_le_mul hi ih (by positivity) (div_nonneg (by positivity) (by linarith)))
    have hn : 0 ≤ ∑ q ∈ s, (1 : ℝ) / q := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / p by positivity) hn]

private lemma modulus {a : ℕ} (ha : 0 < a) (B : ℝ) :
    ∃ M : ℕ, 0 < M ∧ a.Coprime M ∧ B < (M : ℝ) / M.totient := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (Set.indicator_nonneg (fun _ _ => by positivity))
    (c := (∑ p ∈ range (a+1), (1 : ℝ) / p) + B) ?_
  intro u
  simp only [Set.indicator, Set.mem_ofPred_eq, ← sum_filter]
  let s := u.filter Nat.Prime
  rw [← sum_filter_add_sum_filter_not s (fun p => p ≤ a)]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)) fun _ _ _ => by positivity
  · let v := s.filter (fun p => ¬p ≤ a)
    have hv (p) (hp : p ∈ v) := (mem_filter.mp (mem_filter.mp hp).1).2
    have hpos : 0 < ∏ p ∈ v, p := prod_pos fun p hp => (hv p hp).pos
    have hc : a.Coprime (∏ p ∈ v, p) := Nat.Coprime.prod_right fun p hp =>
      ((hv p hp).coprime_iff_not_dvd.mpr fun hd => (mem_filter.mp hp).2 (Nat.le_of_dvd ha hd)).symm
    exact (le_add_of_nonneg_left zero_le_one).trans ((prime_sum v hv).trans (h _ hpos hc))

private def ap (m b : ℕ) (x : ℝ) :=
  (Nat.primesLE ⌊x⌋₊).filter fun p => p % m = b % m

private lemma pnt {m b : ℕ} (hm : 0 < m) (hb : b.Coprime m) :
    Tendsto (fun x : ℝ => ((ap m b x).card : ℝ) / (x / Real.log x)) atTop
      (𝓝 (1 / (m.totient : ℝ))) := by
  let : NeZero m := ⟨hm.ne'⟩
  apply (NumberField.Chebotarev.tendsto_primeCount_primesCongruent m b
    ((ZMod.isUnit_iff_coprime _ _).mpr hb)).congr
  intro x
  rw [TauCeti.primeCount_eq_card, ap, ← TauCeti.image_absNorm_primesLE_rat,
    filter_image, card_image_of_injective _ Rat.HeightOneSpectrum.absNorm_asIdeal_injective]
  rfl

private lemma scaled {m b : ℕ} (hm : 0 < m) (hb : b.Coprime m) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => ((ap m b (c*x)).card : ℝ) / (x / Real.log x)) atTop
      (𝓝 (1 / (m.totient : ℝ) * c)) := by
  have h := (pnt hm hb).comp (tendsto_id.const_mul_atTop hc)
  have h' := (Real.tendsto_log_atTop.const_div_atTop (Real.log c)).add_const 1
  rw [zero_add] at h'
  have hl := (h.mul_const c).div h' one_ne_zero
  rw [div_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_id.const_mul_atTop hc).eventually (eventually_gt_atTop 1)] with x hx hcx
  have hx' := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hn := Real.log_pos (show 1 < c*x from hcx)
  rw [Real.log_mul hc.ne' hx'.ne'] at hn
  simp only [Pi.div_apply, Function.comp_apply, id_eq, Real.log_mul hc.ne' hx'.ne']
  field_simp

private lemma abundant {a b : ℕ} (ha : 0 < a) (hb : b.Coprime a) (C : ℕ) :
    ∃ M d : ℕ, 0 < M ∧ d ≡ b [MOD a] ∧ M ∣ d + 1 ∧
    ∀ᶠ x : ℝ in atTop, C * (ap 1 1 (2 / M * x)).card + (ap (a*M) d (1/2*x)).card <
      (ap (a*M) d x).card := by
  obtain ⟨M,hM,hcop,hbig⟩ := modulus ha (4 * (C : ℝ) * a.totient)
  obtain ⟨d,hd,hd'⟩ := Nat.chineseRemainder hcop b (M-1)
  have hdiv : M ∣ d + 1 := by
    have he := hd'.add_right 1
    rw [Nat.sub_add_cancel hM] at he
    exact (he.dvd_iff (dvd_refl M)).mpr (dvd_refl M)
  refine ⟨M,d,hM,hd,hdiv,?_⟩
  have hda : d.Coprime a := hd.gcd_eq.trans hb
  have hdm : d.Coprime M := hd'.gcd_eq.trans
    ((Nat.coprime_self_sub_left hM).mpr (Nat.coprime_one_left M))
  have hh := hda.mul_right hdm
  have h1 := (scaled (b := 1) (m := 1) (by decide) (by decide)
    (show 0 < (2 : ℝ) / M by positivity)).const_mul (C : ℝ)
  have h2 := scaled (Nat.mul_pos ha hM) hh (show (0 : ℝ) < 1/2 by norm_num)
  have hlt : (C : ℝ) * (1 / (Nat.totient 1 : ℝ) * (2 / M)) +
      1 / ((a*M).totient : ℝ) * (1/2) < 1 / ((a*M).totient : ℝ) := by
    have ha' := Nat.totient_pos.mpr ha
    have hM' := Nat.totient_pos.mpr hM
    rw [Nat.totient_one, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_one]
    rw [lt_div_iff₀ (by positivity)] at hbig
    field_simp
    linarith
  filter_upwards [(h1.add h2).eventually_lt (pnt (Nat.mul_pos ha hM) hh) hlt,
    eventually_gt_atTop 1] with x hx hx'
  have hp := Real.log_pos hx'
  have hxp := zero_lt_one.trans hx'
  rw [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right (by positivity)] at hx
  exact_mod_cast hx

/-- For any fixed ratio, eventually one can find more primes in the required
interval and progression than that ratio times the number of prime coordinates. -/
theorem prime_supply {a b : ℕ} (ha : 0 < a) (hb : b.Coprime a) (C : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∃ P S : Finset ℕ, C * (S.card + 1) ≤ P.card ∧
      (∀ q ∈ S, q.Prime) ∧ ∀ p ∈ P, p.Prime ∧ x/2 < p ∧ (p : ℝ) ≤ x ∧
        p ≡ b [MOD a] ∧ (p+1).primeFactors ⊆ S := by
  obtain ⟨M,d,hM,hd,hdiv,he⟩ := abundant ha hb (2*C)
  have hc : 0 < (2 : ℝ) / M := by positivity
  filter_upwards [he, eventually_gt_atTop (1 : ℝ),
    (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop (max 2 (M : ℝ)))]
    with x hx hx' hlarge
  let S := ap 1 1 (2/M*x)
  let A := ap (a*M) d x
  let B := ap (a*M) d (1/2*x)
  have h2 : (2 : ℝ) ≤ 2/M*x := (le_max_left ..).trans hlarge
  have hm : (M : ℝ) ≤ 2/M*x := (le_max_right ..).trans hlarge
  have hn : 0 ≤ 2/(M : ℝ)*x := by linarith
  have hs : 0 < S.card := card_pos.mpr ⟨2, mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff hn).mpr (by simpa), Nat.prime_two⟩, by decide⟩⟩
  refine ⟨A \ B,S,?_,fun q hq => (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2,?_⟩
  · change 2 * C * S.card + B.card < A.card at hx
    have hle : C * (S.card + 1) ≤ 2 * C * S.card := by nlinarith
    have hsub : B ⊆ A := by
      intro p hp
      obtain ⟨hp,hc'⟩ := mem_filter.mp hp
      obtain ⟨hl,hh⟩ := Nat.mem_primesLE.mp hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨hl.trans (Nat.floor_mono (by linarith)), hh⟩, hc'⟩
    have := card_sdiff_add_card_eq_card hsub
    omega
  intro p hp
  obtain ⟨hA,hB⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hcon⟩ := mem_filter.mp hA
  obtain ⟨hpx,hprime⟩ := Nat.mem_primesLE.mp hp
  have hpx' := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hpx
  have hcon' : p ≡ d [MOD a*M] := hcon
  refine ⟨hprime, ?_, hpx', (hcon'.of_dvd (dvd_mul_right a M)).trans hd, ?_⟩
  · by_contra! hl
    exact hB (mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff (by linarith : 0 ≤ 1/2*x)).mpr (by linarith),hprime⟩, hcon⟩)
  intro q hq
  obtain ⟨hq,hqp,_⟩ := Nat.mem_primeFactors.mp hq
  have hdv := ((hcon'.add_right 1).dvd_iff (dvd_mul_left M a)).mpr hdiv
  obtain ⟨n,heq⟩ := hdv
  have hq' : (q : ℝ) ≤ 2/M*x := by
    rw [heq] at hqp
    rcases hq.dvd_mul.mp hqp with h | h
    · exact (Nat.cast_le.mpr (Nat.le_of_dvd hM h)).trans hm
    · have hn' : 0 < n := Nat.pos_of_ne_zero (by intro e; simp [e] at heq)
      refine (Nat.cast_le.mpr (Nat.le_of_dvd hn' h)).trans ?_
      have eq : (p : ℝ) + 1 = M * (n : ℝ) := by exact_mod_cast heq
      field_simp
      linarith
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hn).mpr hq', hq⟩,
    by simp [Nat.mod_one]⟩

end SigmaPowers
