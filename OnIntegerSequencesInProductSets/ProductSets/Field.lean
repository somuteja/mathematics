module

public import ProductSets.Ideals
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section
open NumberField Polynomial Ideal RingOfIntegers
open scoped Classical nonZeroDivisors

namespace ProductSets
noncomputable section

private theorem conductor_nonzero {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (h : Function.Surjective (aeval (R := ℚ) (θ : K))) : exponent θ ≠ 0 := by
  have clear (y : 𝓞 K) : ∃ b : ℤ, b ≠ 0 ∧ b • y ∈ Algebra.adjoin ℤ {θ} := by
    obtain ⟨q,hq⟩ := h (y : K)
    obtain ⟨b,hb,e⟩ := IsLocalization.integerNormalization_spec ℤ⁰ q
    refine ⟨b, mem_nonZeroDivisors_iff_ne_zero.mp hb, ?_⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨IsLocalization.integerNormalization ℤ⁰ q, ?_⟩
    apply RingOfIntegers.coe_injective
    let φ : 𝓞 K →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
    change φ (aeval θ (IsLocalization.integerNormalization ℤ⁰ q)) = φ _
    rw [← aeval_algHom_apply, ← aeval_map_algebraMap ℚ, e, map_zsmul, map_zsmul]
    change b • aeval (θ : K) q = b • (y : K)
    rw [hq]
  let B := RingOfIntegers.basis K
  choose b hb hc using fun i => clear (B i)
  let d := ∏ i, b i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  have hd' : d ∈ under ℤ (conductor ℤ θ) := by
    apply mem_conductor_iff.mpr
    intro y
    rw [← Algebra.smul_def, ← B.sum_repr y, Finset.smul_sum]
    apply Subalgebra.sum_mem
    intro i _
    obtain ⟨z,hz⟩ := show b i ∣ d from Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    rw [hz, mul_comm, mul_smul, smul_comm (b i)]
    exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (hc i) _) _
  intro he
  rw [exponent, absNorm_eq_zero_iff] at he
  exact hd (by simpa [he] using hd')

theorem field_model {f : ℤ[X]} (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K) (c : ℤ),
      c ≠ 0 ∧ exponent θ ≠ 0 ∧ f ∣ (minpoly ℤ θ).comp (C c * X) := by
  let F := f.map (Int.castRingHom ℚ)
  have hp := hf.isPrimitive hd
  have : Fact (Irreducible F) := ⟨(IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hf⟩
  let K := AdjoinRoot F
  let : NumberField K := NumberField.mk
  let α := AdjoinRoot.root F
  have halg : IsAlgebraic ℤ α := by
    refine ⟨f, hf.ne_zero, ?_⟩
    rw [← aeval_map_algebraMap ℚ]
    exact (AdjoinRoot.aeval_eq (f := F) F).trans AdjoinRoot.mk_self
  obtain ⟨c,hc,hint⟩ := halg.exists_integral_multiple
  let θ : 𝓞 K := ⟨c • α, hint⟩
  have ht : (θ : K) = (c : K) * α := by change c • α = _; rw [zsmul_eq_mul]
  refine ⟨K, inferInstance, inferInstance, θ, c, hc, conductor_nonzero θ ?_, ?_⟩
  · intro y
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨q.comp (C (c : ℚ)⁻¹ * X), ?_⟩
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_inv₀, map_intCast, ht,
      inv_mul_cancel_left₀ (by exact_mod_cast hc : (c : K) ≠ 0)]
    exact AdjoinRoot.aeval_eq _
  · rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp, ← AdjoinRoot.mk_eq_zero,
      ← AdjoinRoot.aeval_eq]
    change aeval α (map (algebraMap ℤ ℚ) _) = 0
    rw [aeval_map_algebraMap, aeval_comp, map_mul, aeval_C, aeval_X]
    change aeval ((c : K) * α) (minpoly ℤ θ) = 0
    rw [← ht]
    let φ : 𝓞 K →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
    change aeval (φ θ) (minpoly ℤ θ) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]

end
end ProductSets

namespace ProductSets
open Finset Filter Real

/-- Number of distinct roots modulo p. -/
noncomputable def rho (f : ℤ[X]) (p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card
  else 0

theorem rho_eq {p : ℕ} [Fact p.Prime] (f : ℤ[X]) :
    rho f p = (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
  rw [rho, dite_eq_left (Fact.out : p.Prime)]

theorem rho_le {p : ℕ} (hp : p.Prime) (f : ℤ[X]) : rho f p ≤ f.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  rw [rho_eq]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

private theorem ideals_at {K : Type} [Field K] [NumberField K] {θ : 𝓞 K}
    {c : ℤ} {f : ℤ[X]} (hd : f ∣ (minpoly ℤ θ).comp (C c * X))
    {p : ℕ} (hp : p.Prime) (hc : ¬(p : ℤ) ∣ c) (he : ¬p ∣ exponent θ) :
    ∃ S : Finset (Ideal (𝓞 K)), S.card = rho f p ∧ ∀ P ∈ S, absNorm P = p := by
  have : Fact p.Prime := ⟨hp⟩
  let A := (f.map (Int.castRingHom (ZMod p))).roots.toFinset
  have fac (x : A) : X - C ((c : ZMod p) * x.val) ∈ monicFactorsMod θ p := by
    rw [monicFactorsMod, Multiset.mem_toFinset,
      Polynomial.mem_normalizedFactors_iff (map_monic_ne_zero (minpoly.monic θ.isIntegral))]
    refine ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr ?_⟩
    have hr := (mem_roots' (p := f.map (Int.castRingHom (ZMod p)))).mp
      (Multiset.mem_toFinset.mp x.prop)
    have eq := eval_eq_zero_of_dvd_of_eval_eq_zero
      (Polynomial.map_dvd (Int.castRingHom (ZMod p)) hd) hr.2
    simpa [map_comp, eval_comp, IsRoot] using eq
  let F (x : A) := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod he).symm ⟨_, fac x⟩
  let g (x : A) : Ideal (𝓞 K) := (F x).val
  have inj : Function.Injective g := by
    intro x y eq
    have h : F x = F y := Subtype.ext eq
    have h' := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod he).symm.injective h
    have e := C_injective (sub_right_inj.mp (congrArg Subtype.val h'))
    exact Subtype.ext (mul_left_cancel₀ (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]) e)
  refine ⟨univ.image g, by rw [card_image_of_injective _ inj, card_univ,
    Fintype.card_coe, rho_eq], ?_⟩
  intro P hP
  obtain ⟨x,_,rfl⟩ := mem_image.mp hP
  have : (g x).IsPrime := (F x).prop.1
  have : (g x).LiesOver (span {(p : ℤ)}) := (F x).prop.2
  rw [← absNorm_pow_inertiaDeg (span {(p : ℤ)}) (g x)]
  have hi : (g x).inertiaDeg ℤ = 1 :=
    (NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' he
      (fac x)).trans (natDegree_X_sub_C _)
  simp [hi, absNorm_span_singleton, Algebra.norm_self]

theorem root_mertens {f : ℤ[X]} (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    {a : ℝ} (ha : 1 < a) :
    ∃ N : ℕ, ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ N < p ∧ p ≤ R) →
      ∑ p ∈ S, (rho f p : ℝ) * (log p / p) ≤ a * log R := by
  obtain ⟨K,_,_,θ,c,hc,he,d⟩ := field_model hf hd
  refine ⟨c.natAbs + exponent θ, ?_⟩
  filter_upwards [ideal_mertens K ha] with R h
  intro S hs
  have aux (p) (hp : p ∈ S) := ideals_at d (hs p hp).1
    (fun h => by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp h)
      have := (hs p hp).2.1
      omega)
    (fun h => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero he) h
      have := (hs p hp).2.1
      omega)
  choose! U hU norm using aux
  have disj : (S : Set ℕ).PairwiseDisjoint U := by
    intro p hp q hq ne
    exact Finset.disjoint_left.mpr fun P h1 h2 => ne ((norm p hp P h1).symm.trans (norm q hq P h2))
  have cost := h (S.biUnion U) (by
    intro P hP
    obtain ⟨p,hp,hP⟩ := mem_biUnion.mp hP
    rw [norm p hp P hP]
    exact ⟨(hs p hp).1,(hs p hp).2.2⟩)
  rw [sum_biUnion disj] at cost
  refine le_trans (le_of_eq (sum_congr rfl ?_)) cost
  intro p hp
  rw [← hU p hp, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun P hP => by rw [norm p hp P hP]

end ProductSets
