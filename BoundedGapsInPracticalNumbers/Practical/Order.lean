module

public import Practical.Core

@[expose] public section

open Nat Finset
namespace Practical

/-- An ordering encoded by successive insertions, starting at 1.
Each insertion records freshness and the bound using precisely the earlier terms. -/
inductive Ordered (w : ℕ → ℕ) (k : ℕ) : Finset ℕ → Prop where
  | start : Ordered w k {1}
  | step {s : Finset ℕ} {d : ℕ} : Ordered w k s → d ∉ s →
      w d ≤ s.sum w + k → Ordered w k (insert d s)

variable {w : ℕ → ℕ} {k m n p a : ℕ} {s t : Finset ℕ}

lemma Ordered.one_mem (h : Ordered w k s) : 1 ∈ s := by
  induction h with
  | start => simp
  | step _ _ _ ih => exact mem_insert_of_mem ih

lemma mul_inj (ha : 0 < a) : Function.Injective (a * ·) :=
  fun _ _ e => Nat.mul_left_cancel ha e

/-- A new layer consists of the divisors having the new maximum p-exponent. -/
lemma layer (hm : 0 < m) (hp : p.Prime) (v : ℕ) :
    (m * p ^ (v+1)).divisors =
    (m * p ^ v).divisors ∪ m.divisors.image (p ^ (v+1) * ·) := by
  have hp0 := hp.pos
  ext d
  simp only [mem_union, mem_image, mem_divisors, ne_eq, mul_eq_zero, pow_eq_zero_iff',
    hm.ne', hp.ne_zero, false_and, or_self, not_false_eq_true, and_true]
  constructor
  · intro hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
    rcases hi.eq_or_lt with rfl|hlt
    · exact Or.inr ⟨x,hx,mul_comm _ _⟩
    · exact Or.inl (mul_dvd_mul hx (pow_dvd_pow _ (by omega)))
  · rintro (hd|⟨x,hx,rfl⟩)
    · exact hd.trans (mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega)))
    · rw [mul_comm]
      exact mul_dvd_mul hx (dvd_refl _)

lemma layer_disjoint (hp : p.Prime) (hc : ¬p ∣ m) (v : ℕ) :
    Disjoint (m * p ^ v).divisors (m.divisors.image (p ^ (v+1) * ·)) := by
  rw [disjoint_left]
  intro d hd h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  have he := (dvd_mul_right _ x).trans (dvd_of_mem_divisors hd)
  rw [pow_succ, mul_comm m] at he
  exact hc (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) he)

lemma layer_sum (ha : 0 < a) (hd : Disjoint t (s.image (a * ·)))
    (hw : ∀ d ∈ s, w (a*d) = w a * w d) :
    (t ∪ s.image (a * ·)).sum w = t.sum w + w a * s.sum w := by
  rw [sum_union hd, sum_image (mul_inj ha).injOn, Finset.mul_sum]
  exact congrArg (t.sum w + ·) (sum_congr rfl hw)

lemma Ordered.extend (ht : Ordered w k t) (hs : Ordered w k s) (ha : 0 < a)
    (hd : Disjoint t (s.image (a * ·))) (hw : ∀ d ∈ s, w (a*d) = w a * w d)
    (hb : w a ≤ t.sum w + k) (hk : k ≤ 1) :
    Ordered w k (t ∪ s.image (a * ·)) := by
  induction hs with
  | start =>
    simp only [image_singleton, mul_one, union_singleton]
    exact ht.step (by simpa using hd) hb
  | @step s d _ hf hle ih =>
    rw [image_insert, union_insert]
    rw [image_insert, disjoint_insert_right] at hd
    have hw' : ∀ x ∈ s, w (a*x) = w a * w x :=
      fun x hx => hw x (mem_insert_of_mem hx)
    apply (ih hd.2 hw').step
    · simp [hd.1, mem_image, (mul_inj ha).eq_iff, hf]
    · rw [hw d (mem_insert_self ..), layer_sum ha hd.2 hw']
      have h := Nat.mul_le_mul_left (w a) hle
      rw [mul_add] at h
      have := Nat.mul_le_mul_left (w a) hk
      omega

lemma sigma_ge (hn : 0 < n) : n ≤ sigma n :=
  single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (mem_divisors_self n hn.ne')

lemma Ordered.represent (h : Ordered id 1 s) (r : ℕ) (hr : r ≤ s.sum id) :
    ∃ t ⊆ s, ∑ d ∈ t, d = r := by
  induction h generalizing r with
  | start =>
    simp at hr
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl|rfl
    · exact ⟨∅,empty_subset _,by simp⟩
    · exact ⟨_,Subset.rfl,by simp⟩
  | @step s d _ hf hb ih =>
    simp only [sum_insert hf, id_eq] at hr hb
    change r ≤ d + s.sum id at hr
    by_cases hl : r ≤ s.sum id
    · obtain ⟨t,ht,he⟩ := ih r hl
      exact ⟨t,ht.trans (subset_insert ..),he⟩
    · change d ≤ s.sum id + 1 at hb
      obtain ⟨t,ht,he⟩ := ih (r-d) (by omega)
      refine ⟨insert d t,insert_subset_insert d ht,?_⟩
      rw [sum_insert (fun h => hf (ht h)),he]
      omega

lemma sigma_order_pow (hm : 0 < m) (hp : p.Prime) (hc : ¬p ∣ m)
    (hb : p ≤ sigma m + 1) (hs : Ordered id 1 m.divisors) (v : ℕ) :
    Ordered id 1 (m*p^v).divisors ∧ p^(v+1) ≤ sigma (m*p^v) + 1 := by
  induction v with
  | zero => simpa using And.intro hs hb
  | succ v ih =>
    have ha := pow_pos hp.pos (v+1)
    have hd := layer_disjoint hp hc v
    constructor
    · rw [layer hm hp v]
      exact ih.1.extend hs ha hd (fun _ _ => rfl) ih.2 (by decide)
    · have he : sigma (m*p^(v+1)) = sigma (m*p^v) + p^(v+1) * sigma m := by
        unfold sigma
        rw [layer hm hp v, layer_sum ha hd (fun _ _ => rfl)]
      rw [he,pow_succ _ (v+1)]
      have h := Nat.mul_le_mul_left (p^(v+1)) hb
      rw [mul_add,mul_one] at h
      omega

def Criterion (n : ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ≤ sigma (prior n p) + 1

lemma sigma_order (hn : 0 < n) (h : Criterion n) : Ordered id 1 n.divisors := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · rw [he,divisors_one]
      exact .start
    obtain ⟨p,hp,hd,a,e⟩ := split_max (by omega : 1 < n)
    have hs := ih _ (prior_smaller hn hp hd) (prior_pos n p) (by
      intro q hq hqd
      rw [prior_prior n (prior_lt_prime hq hqd).le]
      exact h q hq (hqd.trans (prior_dvd hn p)))
    rw [e]
    exact (sigma_order_pow (prior_pos n p) hp
      (fun d => (lt_irrefl p) (prior_lt_prime hp d)) (h p hp hd) hs (a+1)).1

/-- Stewart–Sierpiński, with the empty factorization allowed. -/
theorem stewart_sierpinski (hn : 0 < n) : IsPractical n ↔ Criterion n := by
  constructor
  · intro h p hp hd
    by_contra! hlt
    obtain ⟨s,hs,he⟩ := h.2 (sigma (prior n p)+1) (by omega)
      (hlt.le.trans (le_of_dvd hn hd))
    have hsub : s ⊆ (prior n p).divisors := by
      intro d hds
      refine mem_divisors.mpr ⟨dvd_prior hn (dvd_of_mem_divisors (hs hds)) ?_,(prior_pos _ _).ne'⟩
      intro q _ hqd
      have hle : d ≤ ∑ i ∈ s, i := single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hds
      exact (le_of_dvd (pos_of_mem_divisors (hs hds)) hqd).trans_lt (by omega)
    have hl : ∑ i ∈ s, i ≤ sigma (prior n p) := sum_le_sum_of_subset hsub
    omega
  · exact fun h => ⟨hn,fun r _ hr => (sigma_order hn h).represent r (hr.trans (sigma_ge hn))⟩

theorem B.practical (h : B n) : IsPractical n := by
  apply (stewart_sierpinski h.1).mpr
  intro p hp hd
  have hpos := prior_pos n p
  have := sigma_ge hpos
  by_cases he : p = 2
  · omega
  · have := h.2 p hp hd he
    omega

lemma totient_order_pow (hm : 0 < m) (hp : p.Prime) (hc : ¬p ∣ m)
    (hb : p - 1 ≤ m) (hs : Ordered totient 0 m.divisors) (v : ℕ) :
    Ordered totient 0 (m*p^v).divisors := by
  induction v with
  | zero => simpa using hs
  | succ v ih =>
    rw [layer hm hp v]
    apply ih.extend hs (pow_pos hp.pos _) (layer_disjoint hp hc v) _ _ (by decide)
    · intro d hd
      exact totient_mul (((hp.coprime_iff_not_dvd.mpr hc).pow_left _).of_dvd_right
        (dvd_of_mem_divisors hd))
    · rw [totient_prime_pow_succ hp, sum_totient, add_zero, mul_comm m]
      exact Nat.mul_le_mul_left _ hb

theorem B.totient_order (h : B n) : Ordered totient 0 n.divisors := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := h.1
    by_cases he : n = 1
    · rw [he,divisors_one]
      exact .start
    obtain ⟨p,hp,hd,a,e⟩ := split_max (by omega : 1 < n)
    have hb : p - 1 ≤ prior n p := by
      by_cases he : p = 2
      · have := prior_pos n p
        omega
      · have := h.2 p hp hd he
        omega
    rw [e]
    exact totient_order_pow (prior_pos n p) hp (fun d => (lt_irrefl p) (prior_lt_prime hp d))
      hb (ih _ (prior_smaller hn hp hd) (h.prior_mem p)) (a+1)

lemma Ordered.list (h : Ordered w k s) :
    ∃ l : List ℕ, l.Nodup ∧ l.toFinset = s ∧ l.take 1 = [1] ∧
      ∀ i : ℕ, 0 < i → ∀ hi : i < l.length, w l[i] ≤ (l.take i).toFinset.sum w + k := by
  induction h with
  | start => exact ⟨[1],by simp; intros; omega⟩
  | @step s d _ hf hb ih =>
    obtain ⟨l,hl,rfl,h1,ho⟩ := ih
    have hlen : 1 ≤ l.length := by
      have := congrArg List.length h1
      simp at this
      omega
    refine ⟨l ++ [d],?_,by simp,by rwa [List.take_append_of_le_length hlen],?_⟩
    · simp only [List.nodup_append,hl,List.nodup_singleton,List.mem_singleton,true_and]
      rintro x hx _ rfl rfl
      exact hf (List.mem_toFinset.mpr hx)
    · intro i hi hi'
      rcases lt_or_ge i l.length with hlt|hle
      · rw [List.getElem_append_left hlt,List.take_append_of_le_length hlt.le]
        exact ho i hi hlt
      · simp at hi'
        obtain rfl : i = l.length := by omega
        rw [List.getElem_append_right le_rfl,List.take_left]
        simpa using hb

/-- The strong divisor order with its first two entries fixed. -/
theorem strong_order (h : B n) (he : Even n) :
    ∃ l : List ℕ, l.Nodup ∧ l.toFinset = n.divisors ∧ l.take 2 = [1,2] ∧
      ∀ i : ℕ, 0 < i → ∀ hi : i < l.length, totient l[i] ≤ (l.take i).toFinset.sum totient := by
  obtain ⟨l,hl,hs,h1,ho⟩ := h.totient_order.list
  simp only [add_zero] at ho
  refine ⟨l,hl,hs,?_,ho⟩
  have h2 : 2 ∈ l := List.mem_toFinset.mp (hs.symm ▸
    (mem_divisors.mpr ⟨even_iff_two_dvd.mp he,h.1.ne'⟩ : 2 ∈ n.divisors))
  match l with
  | [] => simp at h1
  | [x] => simp at h1 h2; omega
  | x :: y :: l =>
    have hy := ho 1 (by decide) (by simp)
    simp at h1
    subst x
    simp at hy
    have hypos := pos_of_mem_divisors (show y ∈ n.divisors by rw [← hs]; simp)
    have hpos := totient_pos.mpr hypos
    have hne : y ≠ 1 := by
      intro e
      simp [e] at hl
    have heq := (totient_eq_one_iff.mp (show totient y = 1 by omega)).resolve_left hne
    simp [heq]

end Practical
