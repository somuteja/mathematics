module

public import GaussianWalks.Count
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace GaussianWalks
open Finset

variable {n K : ℕ}

/-- A sequence containing n but omitting a given avoidable difference. -/
theorem avoid_sequence {d : ℕ} (hd : 0 < d) (h : d ∉ A n) :
    ∃ z l, Walk z l ∧ Has (trace z l) n ∧ ¬Has (trace z l) d := by
  rw [mem_A_iff_sequence hd] at h
  push Not at h
  exact h

private theorem large (hn : 14 ≤ n) :
    5 ≤ cutoff n ∧ cutoff n < n ∧ n < (cutoff n-1)*cutoff n := by
  have h : 5 ≤ cutoff n := Nat.le_sqrt.mpr (by omega)
  obtain ⟨hl,hu⟩ := cutoff_bounds n
  refine ⟨h,by nlinarith,?_⟩
  rw [Nat.sub_mul,one_mul]
  have : n + cutoff n < cutoff n * cutoff n := by nlinarith
  omega

theorem question_2 (hn : 0 < n) :
    A n = (n.divisors : Set ℕ) ↔ n ∈ ({1,2,4,6,12} : Set ℕ) := by
  by_cases h : n < 14
  · rw [← coe_obstructions hn,Finset.coe_inj]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    interval_cases n <;> decide
  have ⟨hc,_,hl⟩ := large (not_lt.mp h)
  have hd (d : ℕ) (hp : 0 < d) (hle : d ≤ cutoff n)
      (he : A n = (n.divisors : Set ℕ)) : d ∣ n := by
    have hx := corollary_2_4 hp (n := n) (by rw [sq]; exact Nat.le_sqrt.mp hle)
    rw [he] at hx
    exact (Nat.mem_divisors.mp hx).1
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro he
    have hcop : (cutoff n-1).Coprime (cutoff n) := by
      have h' : (cutoff n-1).Coprime (cutoff n-1+1) := by simp
      rwa [Nat.sub_add_cancel (by omega)] at h'
    have := Nat.le_of_dvd hn (hcop.mul_dvd_of_dvd_of_dvd
      (hd _ (by omega) (by omega) he) (hd _ (by omega) le_rfl he))
    omega
  · omega

/-- Question 4 includes every proper nontrivial divisor. -/
def Neighbors (n : ℕ) : Prop :=
  ∃ z l, Walk z l ∧ Has (trace z l) n ∧
    ∀ d : ℕ, d ∣ n → 1 < d → d < n →
      (d-1 ∣ n ∧ d+1 ∣ n) ∨ ¬Has (trace z l) (d-1 : ℕ) ∨ ¬Has (trace z l) (d+1 : ℕ)

/-- Question 5 uses the strict upper bound d < n-K. -/
def Windows (n K : ℕ) : Prop :=
  ∃ z l, Walk z l ∧ Has (trace z l) n ∧
    ∀ d : ℕ, d ∣ n → K < d → d < n-K →
      (∀ e ∈ Icc (d-K) (d+K), e ∣ n) ∨
      ∃ e ∈ Icc (d-K) (d+K), ¬Has (trace z l) e

theorem Neighbors.windows (h : Neighbors n) : Windows n 1 := by
  obtain ⟨z,l,w,hz,h⟩ := h
  refine ⟨z,l,w,hz,fun d hd hlo hhi => ?_⟩
  rcases h d hd hlo (by omega) with h|h|h
  · left
    intro e he
    have := mem_Icc.mp he
    rcases show e = d-1 ∨ e = d ∨ e = d+1 by omega with rfl|rfl|rfl
    · exact h.1
    · exact hd
    · exact h.2
  · exact .inr ⟨_,mem_Icc.mpr ⟨le_rfl,by omega⟩,h⟩
  · exact .inr ⟨_,mem_Icc.mpr ⟨by omega,le_rfl⟩,h⟩

theorem Windows.successor (h : Windows n K) (hk : 0 < K) (hc : cutoff n < n)
    {d : ℕ} (hd : d ∣ n) (hlo : K < d) (hhi : d ≤ cutoff n-K) : d+1 ∣ n := by
  obtain ⟨z,l,w,hz,h⟩ := h
  rcases h d hd hlo (by omega) with all|⟨e,he,he'⟩
  · exact all (d+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
  · have := mem_Icc.mp he
    have hp : 0 < e := by omega
    have ha : e ∈ A n := corollary_2_4 hp (by rw [sq]; apply Nat.le_sqrt.mp; change e ≤ cutoff n; omega)
    exact (he' ((mem_A_iff_sequence hp).mp ha z l w hz)).elim

private theorem no_middle (h : Windows n K) (hk : 0 < K) (hc : cutoff n < n)
    (hb : n < (cutoff n-K)*(cutoff n-K+1)) {d : ℕ} (hd : d ∣ n)
    (hlo : K < d) (hhi : d ≤ cutoff n-K) : False := by
  let a := Nat.findGreatest (· ∣ n) (cutoff n-K)
  have ha : a ∣ n := Nat.findGreatest_spec (P := (· ∣ n)) hhi hd
  have hl : d ≤ a := Nat.le_findGreatest hhi hd
  have hu : a ≤ cutoff n-K := Nat.findGreatest_le _
  have ha' := h.successor hk hc ha (by omega) hu
  have he : a = cutoff n-K := by
    by_contra hne
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self a) (by omega) ha'
  have hcop : a.Coprime (a+1) := by simp
  have := Nat.le_of_dvd (show 0 < n by omega) (hcop.mul_dvd_of_dvd_of_dvd ha ha')
  rw [he] at this
  omega

private theorem small_factor {m B : ℕ} (hm : 2 ≤ m) (h : ¬m.Prime)
    (hb : m < B*(B+1)) : ∃ d, d ∣ m ∧ 1 < d ∧ d ≤ B := by
  obtain ⟨d,hd,h₁,h₂⟩ := Nat.exists_dvd_of_not_prime hm h
  have hp := Nat.pos_of_dvd_of_pos hd (by omega)
  by_cases hle : d ≤ B
  · exact ⟨d,hd,by omega,hle⟩
  obtain ⟨a,rfl⟩ := hd
  refine ⟨a,dvd_mul_left ..,?_,?_⟩
  · by_contra! ha
    interval_cases a <;> simp_all
  · by_contra! ha
    nlinarith

private theorem neighbors_of_gap {g : ℕ} (hn : 0 < n) (hg : 0 < g)
    (h : g ∉ obstructions n)
    (ht : ∀ d ∈ Icc 2 (n-1), d ∣ n →
      (d-1 ∣ n ∧ d+1 ∣ n) ∨ d-1 = g ∨ d+1 = g) : Neighbors n := by
  obtain ⟨z,l,w,hz,hg'⟩ := avoid_sequence hg (mt (mem_obstructions hn).mpr h)
  refine ⟨z,l,w,hz,fun d hd hlo hhi => ?_⟩
  rcases ht d (mem_Icc.mpr ⟨hlo,by omega⟩) hd with hh|rfl|rfl
  · exact .inl hh
  · exact .inr (.inl hg')
  · exact .inr (.inr hg')

theorem question_4 (hn : 0 < n) :
    Neighbors n ↔ n.Prime ∨ n ∈ ({1,4,6,12} : Set ℕ) := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hl : 14 ≤ n
    · obtain ⟨h₁,h₂,h₃⟩ := large hl
      left
      by_contra hnp
      have hb : n < (cutoff n-1)*(cutoff n-1+1) := by simpa [Nat.sub_add_cancel (show 1 ≤ cutoff n by omega)] using h₃
      obtain ⟨d,hd,hlo,hhi⟩ := small_factor (by omega : 2 ≤ n) hnp hb
      exact no_middle h.windows (by decide) h₂ hb hd hlo hhi
    have test (d : ℕ) (hd : d ∣ n) (hlo : 1 < d) (hs : (d+1)*(d+1) ≤ 2*n) : d+1 ∣ n := by
      have hc : d+1 ≤ cutoff n := Nat.le_sqrt.mpr hs
      have := (cutoff_bounds n).1
      exact h.windows.successor (by decide) (by nlinarith) hd hlo (by omega)
    have : n ≤ 13 := by omega
    interval_cases n <;> try decide
    · exact absurd (test 2 (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (test 3 (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (test 2 (by decide) (by decide) (by decide)) (by decide)
  · rintro (hp|rfl|rfl|rfl|rfl)
    · refine ⟨fun i => (i,0),n,?_,?_,?_⟩
      · intro i _; simp [Step]
      · exact ⟨(0,0),⟨0,by omega,by simp⟩,n,le_rfl,by simp [shift]⟩
      · intro d hd hlo hhi
        have := hp.eq_one_or_self_of_dvd d hd
        omega
    · exact neighbors_of_gap hn (g := 2) (by decide) (by decide) (by decide)
    · exact neighbors_of_gap hn (g := 3) (by decide) (by decide) (by decide)
    · exact neighbors_of_gap hn (g := 4) (by decide) (by decide) (by decide)
    · exact neighbors_of_gap hn (g := 5) (by decide) (by decide) (by decide)


/-- The infinite family in Question 5. -/
def Family (n K : ℕ) : Prop :=
  ∃ m p : ℕ, 1 ≤ m ∧ m ≤ K ∧ 2*K+1 ≤ p ∧ p.Prime ∧ n = m*p

theorem family_windows (h : Family n K) : Windows n K := by
  obtain ⟨m,p,hm,hk,hp,hprime,rfl⟩ := h
  have hn : 0 < m*p := Nat.mul_pos hm hprime.pos
  have hav : p+1 ∉ A (m*p) := by
    apply avoids hn (by omega) (k := m) (r := -(m : ℤ)) (by omega)
    · push_cast; ring
    · omega
    · omega
    · simp
  obtain ⟨z,l,w,hz,hg⟩ := avoid_sequence (by omega) hav
  refine ⟨z,l,w,hz,fun d hd hlo _ => .inr ?_⟩
  have hpd : p ∣ d := by
    by_contra hnot
    have := Nat.le_of_dvd hm ((hprime.coprime_iff_not_dvd.mpr hnot).symm.dvd_of_dvd_mul_right hd)
    omega
  obtain ⟨a,rfl⟩ := hpd
  rw [mul_comm m p] at hd
  have ha := Nat.le_of_dvd hm (Nat.dvd_of_mul_dvd_mul_left hprime.pos hd)
  have hap : 0 < a := Nat.pos_of_mul_pos_left (by omega : 0 < p*a)
  refine ⟨p*a+a,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rintro ⟨x,⟨i,hi,rfl⟩,j,hj,he⟩
  rw [show ((p*a+a : ℕ) : ℤ) = (a : ℤ)*((p+1 : ℕ) : ℤ) by push_cast; ring] at he
  exact hg (divisor (by omega) (by omega : 0 < (a : ℤ)) (he ▸ w.route hi hj))

private theorem family_of_large {K n : ℕ} (hk : 0 < K) (hn : (K*K+6*K+6)^2 ≤ n)
    (h : Windows n K) : Family n K := by
  have hc : K*K+6*K+6 ≤ cutoff n := Nat.le_sqrt.mpr (by rw [sq] at hn; omega)
  have hc' : 6*K+6 ≤ cutoff n := by omega
  obtain ⟨hl,hu⟩ := cutoff_bounds n
  have hcn : cutoff n < n := by nlinarith
  have hb : n < (cutoff n-K)*(cutoff n-K+1) := by
    have he : cutoff n-K+K = cutoff n := by omega
    nlinarith [sq_nonneg (cutoff n-K), show cutoff n+1 ≤ (cutoff n-K)+(cutoff n-K)/2 by omega,
      show 6*(cutoff n+1) ≤ 8*(cutoff n-K) by omega]
  let m := Nat.findGreatest (· ∣ n) K
  have hm : m ∣ n := Nat.findGreatest_spec (P := (· ∣ n)) hk (one_dvd _)
  have hm₁ : 1 ≤ m := Nat.le_findGreatest hk (one_dvd _)
  have hm₂ : m ≤ K := Nat.findGreatest_le _
  let p := n/m
  have he : m*p = n := Nat.mul_div_cancel' hm
  have hp : 2*K+1 ≤ p := by
    by_contra! hw
    have := Nat.mul_le_mul hm₂ (show p ≤ 2*K by omega)
    nlinarith [show 2*K+1 ≤ cutoff n by omega]
  refine ⟨m,p,hm₁,hm₂,hp,?_,he.symm⟩
  by_contra hnp
  have hpn : p ∣ n := ⟨m,by rw [mul_comm,he]⟩
  obtain ⟨a,ha,ha₁,ha₂⟩ := small_factor (by omega : 2 ≤ p) hnp
    ((Nat.le_of_dvd (by omega : 0 < n) hpn).trans_lt hb)
  have hak : a ≤ K := le_of_not_gt (fun hgt => no_middle h hk hcn hb (ha.trans hpn) hgt ha₂)
  have hma : m*a ∣ n := he ▸ mul_dvd_mul_left m ha
  have hma' : K < m*a := by
    by_contra! hw
    have : m*a ≤ m := Nat.le_findGreatest hw hma
    nlinarith
  exact no_middle h hk hcn hb hma hma' ((Nat.mul_le_mul hm₂ hak).trans (by omega))

/-- The family always works. Only finitely many other positive n work. -/
theorem question_5 (hk : 0 < K) :
    (∀ n, Family n K → Windows n K) ∧
    {n : ℕ | 0 < n ∧ Windows n K ∧ ¬Family n K}.Finite := by
  refine ⟨fun _ => family_windows,(Set.finite_Iio ((K*K+6*K+6)^2)).subset ?_⟩
  rintro n ⟨_,hw,hn⟩
  exact lt_of_not_ge fun h => hn (family_of_large hk h hw)

end GaussianWalks
