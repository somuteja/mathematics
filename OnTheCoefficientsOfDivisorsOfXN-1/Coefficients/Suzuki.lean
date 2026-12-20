module
public import Coefficients.Sequences
public import Coefficients.Cluster
public import Coefficients.Primes

/-! A single cyclotomic factor already contains the entire interval.
Further prime-square factors preserve the required coefficients. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace Coefficients

/-- Each odd prime increases the odd-position coefficient by one.
The next even-position coefficient gives its negative. -/
private theorem interval (n : ℕ) :
    ∃ d r : ℕ, 1 < d ∧ (cyclotomic d ℤ).coeff r ≠ 0 ∧
      ∀ z : ℤ, - (n:ℤ) ≤ z → z ≤ n →
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ r ∧ (cyclotomic d ℤ).coeff i = z := by
  obtain ⟨b,s,hb,hs,h⟩ := lemma_2_2 (2*n+3)
  have ne : ¬ Even s.card := by rw [hs,Nat.even_iff]; omega
  have eq := cluster hb s h
  dsimp only at eq
  rw [ite_eq_right ne, ← map_mul, jet_eq] at eq
  let f := cyclotomic (index s) ℤ
  have odd (p) (hp : p ∈ s) : p % 2 = 1 := by
    obtain ⟨pr,gt,_⟩ := h p hp
    exact Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have step (i : ℕ) (hi : i < 2*b) :
      f.coeff (i+1) + f.coeff i = if i+1 ∈ s then 1 else 0 := by
    have e := eq (i+1) hi
    rw [mul_add,mul_one,coeff_add,coeff_mul_X,sparse,coeff_add,finsetSum_coeff] at e
    simp only [coeff_X_pow, sum_ite_eq, coeff_one, Nat.succ_ne_zero, ite_false, zero_add] at e
    exact e
  let c (j : ℕ) := -f.coeff (2*j)
  have zero : c 0 = -1 := by simp [c,f,cyclotomic_coeff_zero ℤ (index_gt h)]
  have pair (j : ℕ) (hj : j < b) : f.coeff (2*j+1) = c (j+1) := by
    have e := step (2*j+1) (by omega)
    rw [ite_eq_right (by intro hp; have := odd _ hp; omega)] at e
    unfold c
    rw [show 2*(j+1) = 2*j+1+1 by omega]
    omega
  have diff (j : ℕ) (hj : j < b) :
      c (j+1) - c j = if 2*j+1 ∈ s then 1 else 0 := by
    rw [← pair j hj, ← step (2*j) (by omega)]
    simp [c]
  have last : c b = 2*(n:ℤ)+2 := by
    have a : #((range b).filter (fun j => 2*j+1 ∈ s)) = s.card := by
      refine card_bij (fun j _ => 2*j+1) (fun _ hj => (mem_filter.mp hj).2)
        (fun _ _ _ _ e => by omega) ?_
      intro p hp
      have := odd p hp
      have := (h p hp).2.2
      exact ⟨p/2,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [show 2*(p/2)+1 = p by omega]⟩,
        by omega⟩
    have e := sum_range_sub c b
    rw [sum_congr rfl (fun i hi => diff i (mem_range.mp hi)), sum_boole, a, hs, zero] at e
    omega
  refine ⟨index s,2*b,index_gt h,by unfold c f at last; omega,?_⟩
  intro z lo hi
  have v : ∃ j, c j ≥ (z.natAbs : ℤ) := ⟨b, by omega⟩
  have a := Nat.find_spec v
  have le : Nat.find v ≤ b := Nat.find_min' v (by omega)
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find v ≠ 0 by
    intro eq0; rw [eq0,zero] at a; omega)
  have m := Nat.find_min v (show j < Nat.find v by omega)
  rw [e,Nat.succ_eq_add_one] at a
  have d := diff j (by omega)
  have w : c (j+1) = z.natAbs := by split at d <;> omega
  by_cases hz : 0 ≤ z
  · exact ⟨2*j+1,by omega,by omega,by rw [pair j (by omega),w]; omega⟩
  · exact ⟨2*(j+1),by omega,by omega,by unfold c f at w; omega⟩

private theorem pad (d r : ℕ) (hd : 1 < d) (k : ℕ) :
    ∃ s : Finset ℕ, s.card = k+1 ∧ (∀ i ∈ s, 1 < i) ∧
      jet r (product s) = jet r (cyclotomic d ℤ) := by
  induction k with
  | zero => exact ⟨{d}, by simp [product,hd]⟩
  | succ k ih =>
    obtain ⟨s,hs,h,e⟩ := ih
    obtain ⟨p,gt,pr⟩ := Nat.exists_infinite_primes (max r (s.sup id) + 1)
    have le := Nat.le_mul_of_pos_left p pr.pos
    have pp : 1 < p*p := pr.one_lt.trans_le le
    have ne : p*p ∉ s := fun hp => by
      have : p*p ≤ s.sup id := le_sup (f := id) hp
      omega
    have z := congrArg Units.val (phi_repeated (r := r) pr.pos pr (by omega) (dvd_refl p))
    rw [phi_val, normalized, ite_eq_right (by omega), ite_eq_right pp.ne', Units.val_one] at z
    refine ⟨insert (p*p) s,by rw [card_insert_of_notMem ne,hs],
      fun _ hi => (mem_insert.mp hi).elim (fun eq => eq.symm ▸ pp) (h _),?_⟩
    unfold product at *
    rw [prod_insert ne,map_mul,z,one_mul,e]

/-- The m distinct monic irreducibles in this factorization are exactly the
monic irreducible divisors of f. -/
def Exactly (m : ℕ) (f : ℤ[X]) : Prop :=
  ∃ s : Finset ℕ, s.card = m ∧ (∀ i ∈ s, 0 < i) ∧ f = product s

theorem Exactly.card {m : ℕ} {f : ℤ[X]} (h : Exactly m f) :
    ∃ t : Finset ℤ[X], t.card = m ∧
      ∀ g, g ∈ t ↔ g.Monic ∧ Irreducible g ∧ g ∣ f := by
  classical
  obtain ⟨s,hs,hp,rfl⟩ := h
  refine ⟨s.image (fun i => cyclotomic i ℤ),
    by rw [card_image_of_injective _ cyclotomic_injective,hs],fun g => ?_⟩
  constructor
  · intro hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact ⟨cyclotomic.monic ..,cyclotomic.irreducible (hp i hi),dvd_prod_of_mem _ hi⟩
  rintro ⟨hm,ir,dv⟩
  obtain ⟨i,hi,di⟩ := (ir.prime.dvd_finsetProd_iff _).mp dv
  exact mem_image.mpr ⟨i,hi,(eq_of_monic_of_associated hm (cyclotomic.monic ..)
    ((ir.dvd_irreducible_iff_associated (cyclotomic.irreducible (hp i hi))).mp di)).symm⟩

theorem proposition_2_1 (n m : ℕ) (hm : 0 < m) :
    ∃ (l : ℕ) (f : ℤ[X]), 0 < l ∧ f ∣ X ^ l - 1 ∧ Exactly m f ∧
      ∀ z : ℤ, -(n:ℤ) ≤ z → z ≤ n → ∃ i ∈ Ioc 0 f.natDegree, f.coeff i = z := by
  obtain ⟨d,r,hd,ne,h⟩ := interval n
  obtain ⟨s,hs,hp,e⟩ := pad d r hd (m-1)
  have pos : ∀ i ∈ s, 0 < i := fun i hi => lt_trans Nat.zero_lt_one (hp i hi)
  obtain ⟨l,hl,dv⟩ := product_dvd pos
  have eq := jet_eq.mp e
  have le : r ≤ (product s).natDegree := by
    by_contra! lt
    exact ne ((eq r le_rfl).symm.trans (coeff_eq_zero_of_natDegree_lt lt))
  refine ⟨l,_,hl,dv,⟨s,by omega,pos,rfl⟩,fun z lo hi => ?_⟩
  obtain ⟨i,pi,li,ei⟩ := h z lo hi
  exact ⟨i,mem_Ioc.mpr ⟨pi,li.trans le⟩,(eq i li).trans ei⟩

end Coefficients
