module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Counting labelled edges by cuts

For each prime p, multiplication by an integer prime to p preserves the
corresponding equivalence classes. A cut in the two copies of B can therefore
isolate a label with a fresh prime. This also works for arbitrary complex factors.
-/

namespace ProductSets
open Finset
open scoped Classical

/-- Membership in the product set B · B. -/
def InProduct (B : Finset ℂ) (z : ℂ) : Prop := ∃ x ∈ B, ∃ y ∈ B, x * y = z

/-- A graph with a cut of size at most d hitting every nonempty subgraph
(in the sense that the cut may depend on the subgraph). -/
theorem cut_bound {ι V : Type*} (L R : ι → V) (E : Finset ι) (S : Finset V) (d : ℕ)
    (ends : ∀ i ∈ E, L i ∈ S ∧ R i ∈ S)
    (cuts : ∀ T ⊆ E, T.Nonempty → ∃ f : V → Prop,
      (∃ i ∈ T, f (L i) ∧ ¬f (R i)) ∧
      (T.filter fun i => ¬(f (L i) ↔ f (R i))).card ≤ d) :
    E.card ≤ d * (S.card - 1) := by
  induction S using Finset.strongInductionOn generalizing E with
  | _ S ih =>
    by_cases h : E.Nonempty
    · obtain ⟨f, ⟨i, hi, hl, hr⟩, hc⟩ := cuts E (Subset.refl _) h
      let A := S.filter f
      let B := S.filter fun v => ¬f v
      have ha : A.Nonempty := ⟨_, mem_filter.mpr ⟨(ends i hi).1, hl⟩⟩
      have hb : B.Nonempty := ⟨_, mem_filter.mpr ⟨(ends i hi).2, hr⟩⟩
      have sum : A.card + B.card = S.card := card_filter_add_card_filter_not f
      have pa := card_pos.mpr ha
      have pb := card_pos.mpr hb
      have sub (U : Finset V) (hu : U ⊆ S) (hs : U.card < S.card) :
          (E.filter fun j => L j ∈ U ∧ R j ∈ U).card ≤ d * (U.card - 1) := by
        apply ih U (ssubset_iff_of_subset hu |>.mpr (by
          by_contra! h'
          exact hs.not_ge (card_le_card h')))
        · exact fun j hj => (mem_filter.mp hj).2
        · exact fun T hT => cuts T (hT.trans (filter_subset _ _))
      have ca := sub A (filter_subset _ _) (by omega)
      have cb := sub B (filter_subset _ _) (by omega)
      let X := E.filter fun j => L j ∈ A ∧ R j ∈ A
      let Y := E.filter fun j => L j ∈ B ∧ R j ∈ B
      let Z := E.filter fun j => ¬(f (L j) ↔ f (R j))
      have cov : E ⊆ X ∪ Y ∪ Z := by
        intro j hj
        simp only [X, Y, Z, A, B, mem_union, mem_filter, hj, (ends j hj).1, (ends j hj).2]
        tauto
      calc
        _ ≤ _ := card_le_card cov
        _ ≤ X.card + Y.card + Z.card :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
        _ ≤ _ := Nat.add_le_add (Nat.add_le_add ca cb) hc
        _ = _ := by rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
    · simp [not_nonempty_iff_eq_empty.mp h]

private def left (p : ℤ) (x y : ℂ) : Prop :=
  ∃ a b : ℤ, ¬p ∣ a ∧ ¬p ∣ b ∧ y * b = x * a

private def right (p : ℤ) (x y : ℂ) : Prop :=
  ∃ a b : ℤ, ¬p ∣ a ∧ ¬p ∣ b ∧ x * y * b = a

private theorem same_side {p n : ℤ} (hp : Prime p) {x y z : ℂ}
    (hy : y * z = n) (hn : ¬p ∣ n) : left p x y ↔ right p x z := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨n*b,a,hp.not_dvd_mul hn hb,ha,by
      push_cast
      rw [← hy]
      linear_combination -z * h⟩
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨n*b,a,hp.not_dvd_mul hn hb,ha,by
      push_cast
      rw [← hy]
      linear_combination -y * h⟩

/-- Each nonempty subfamily has a prime occurring at least once and at most d times. -/
theorem product_bound {ι : Type*} (B : Finset ℂ) (E : Finset ι) (a : ι → ℤ) (d : ℕ)
    (hB : ∀ i ∈ E, InProduct B (a i))
    (sparse : ∀ T ⊆ E, T.Nonempty → ∃ p : ℕ, p.Prime ∧
        (∃ i ∈ T, (p : ℤ) ∣ a i) ∧ (T.filter fun i => (p : ℤ) ∣ a i).card ≤ d) :
    E.card ≤ d * (2 * B.card - 1) := by
  unfold InProduct at hB
  choose! x hx y hy he using hB
  let S := (univ : Finset Bool) ×ˢ B
  have size : S.card = 2 * B.card := by simp [S]
  rw [← size]
  apply cut_bound (fun i => (false, x i)) (fun i => (true, y i)) E S d
  · intro i hi
    simp [S, hx i hi, hy i hi]
  intro T ht h
  obtain ⟨p, hp, ⟨i, hi, hd⟩, hc⟩ := sparse T ht h
  have pp := Nat.prime_iff_prime_int.mp hp
  refine ⟨fun v => if v.1 then right p (x i) v.2 else left p (x i) v.2,
    ⟨i, hi, ?_, ?_⟩, le_trans (card_le_card ?_) hc⟩
  · exact show left p _ _ from ⟨1,1,pp.not_dvd_one,pp.not_dvd_one,rfl⟩
  · change ¬right p (x i) (y i)
    rintro ⟨u,b,ha,_,hab⟩
    rw [he i (ht hi)] at hab
    have eq : a i * b = u := by exact_mod_cast hab
    exact ha (eq ▸ dvd_mul_of_dvd_left hd _)
  · intro j hj
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj, by
      by_contra h'
      exact hn (same_side pp (x := x i) (he j (ht hj)) h')⟩

end ProductSets
