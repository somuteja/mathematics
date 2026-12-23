module

public import Complements.Translation

/-! Section 3. Test each integer in increasing order against the full
family of counting inequalities. The accepted integers are precisely the
successive minima in (1) and (2). -/
@[expose] public section
noncomputable section
open scoped Classical Pointwise

namespace Complements.Paper

def fits (α : ℝ) (B S : Set ℕ) : Prop :=
  ∀ q : ℕ, count (S + B) q ≤ α * q

def before (S : Set ℕ) (n : ℕ) : Set ℕ := S ∩ Set.Iio n

/-- Include a candidate exactly when the enlarged prefix still fits. -/
def greedy (α : ℝ) (B : Set ℕ) : Set ℕ :=
  Nat.strongRec (motive := fun _ => Prop) fun n prev =>
    fits α B (insert n {a | ∃ h : a < n, prev a h})

theorem greedy_test (α : ℝ) (B : Set ℕ) (n : ℕ) :
    n ∈ greedy α B ↔ fits α B (insert n (before (greedy α B) n)) := by
  have e : {a | ∃ _ : a < n, a ∈ greedy α B} = before (greedy α B) n := by
    ext a
    change (∃ _ : a < n, a ∈ greedy α B) ↔ a ∈ greedy α B ∧ a < n
    exact ⟨fun ⟨h, ha⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨h, ha⟩⟩
  rw [← e]
  change greedy α B n ↔ _
  unfold greedy
  rw [Nat.strongRec_eq]
  rfl

theorem prefix_fits {α : ℝ} (hα : 0 ≤ α) (B : Set ℕ) (n : ℕ) :
    fits α B (before (greedy α B) n) := by
  induction n with
  | zero =>
    intro q
    have he : before (greedy α B) 0 = ∅ := by ext; simp [before]
    rw [he, Set.empty_add]
    simpa [count] using mul_nonneg hα (Nat.cast_nonneg (α := ℝ) q)
  | succ n ih =>
    by_cases h : n ∈ greedy α B
    · have he : before (greedy α B) (n+1) = insert n (before (greedy α B) n) := by
        ext x
        simp only [before, Set.mem_inter_iff, Set.mem_Iio, Set.mem_insert_iff]
        grind
      rw [he]
      exact (greedy_test _ _ _).mp h
    · have he : before (greedy α B) (n+1) = before (greedy α B) n := by
        ext x
        simp only [before, Set.mem_inter_iff, Set.mem_Iio]
        grind
      rwa [he]

private theorem count_agree {S T : Set ℕ} {q : ℕ}
    (h : ∀ x, 1 ≤ x → x ≤ q → (x ∈ S ↔ x ∈ T)) : count S q = count T q := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [h (i+1) (by omega) hi]

theorem greedy_fits {α : ℝ} (hα : 0 ≤ α) (B : Set ℕ) : fits α B (greedy α B) := by
  intro q
  refine le_trans (le_of_eq (count_agree ?_)) (prefix_fits hα B (q+1) q)
  intro x _ hx
  rw [Set.mem_add, Set.mem_add]
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    exact ⟨a, ⟨ha, show a < q+1 by omega⟩, b, hb, e⟩
  · rintro ⟨a, ha, b, hb, e⟩
    exact ⟨a, ha.1, b, hb, e⟩

/-- The witness to a rejected choice can be taken in [n,n+M],
as in inequalities (3)–(5). -/
theorem rejection {α : ℝ} (hα : 0 ≤ α) {B : Set ℕ} {M : ℕ}
    (hM : ∀ b ∈ B, b ≤ M) {n : ℕ} (hn : n ∉ greedy α B) :
    ∃ q, n ≤ q ∧ q ≤ n+M ∧
      α * q < count (insert n (before (greedy α B) n) + B) q := by
  have h := mt (greedy_test α B n).mpr hn
  unfold fits at h
  push Not at h
  obtain ⟨q, hq⟩ := h
  let S := insert n (before (greedy α B) n) + B
  have hl : n ≤ q := by
    by_contra! he
    have hc : count S q = count (before (greedy α B) n + B) q := by
      apply count_agree
      intro x _ hx
      rw [Set.mem_add, Set.mem_add]
      constructor
      · rintro ⟨a, ha, b, hb, e⟩
        exact ⟨a, (Set.mem_insert_iff.mp ha).resolve_left (by omega), b, hb, e⟩
      · rintro ⟨a, ha, b, hb, e⟩
        exact ⟨a, Set.mem_insert_of_mem _ ha, b, hb, e⟩
    exact (not_lt_of_ge (hc.le.trans (prefix_fits hα B n q))) hq
  by_cases hu : q ≤ n+M
  · exact ⟨q, hl, hu, hq⟩
  have hc (r : ℕ) (hr : n+M ≤ r) : count S r = count S (n+M) := by
    induction r, hr using Nat.le_induction with
    | base => rfl
    | succ r hr ih =>
      have hnot : r+1 ∉ S := by
        intro he
        obtain ⟨a, ha, b, hb, e⟩ := Set.mem_add.mp he
        have hb' := hM b hb
        have ha' : a ≤ n := (Set.mem_insert_iff.mp ha).elim
          (fun h => h.le) (fun h => Nat.le_of_lt h.2)
        omega
      rw [count_succ, ite_eq_right hnot, add_zero, ih]
  refine ⟨n+M, by omega, le_rfl, ?_⟩
  change α * ↑(n+M) < count S (n+M)
  rw [← hc q (by omega)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hα) hq

/-- At a hole the failed test bounds the deficit. Inside a block the
count goes up by one at every step, so the deficit cannot increase. -/
theorem greedy_lower {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    {B : Set ℕ} (hz : 0 ∈ B) {M : ℕ} (hM : ∀ b ∈ B, b ≤ M) (n : ℕ) :
    α * n - (M + 1 : ℝ) ≤ count (greedy α B + B) n := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    by_cases h : n+1 ∈ greedy α B
    · have hs : n+1 ∈ greedy α B + B := Set.mem_add.mpr ⟨n+1, h, 0, hz, rfl⟩
      rw [count_succ, ite_eq_left hs, Nat.cast_succ]
      linarith
    obtain ⟨q, hl, hu, hq⟩ := rejection h₀ hM h
    let S := insert (n+1) (before (greedy α B) (n+1)) + B
    have hc : count S n = count (greedy α B + B) n := by
      apply count_agree
      intro x _ hx
      rw [Set.mem_add, Set.mem_add]
      constructor
      · rintro ⟨a, ha, b, hb, e⟩
        exact ⟨a, ((Set.mem_insert_iff.mp ha).resolve_left (by omega)).1, b, hb, e⟩
      · rintro ⟨a, ha, b, hb, e⟩
        exact ⟨a, Set.mem_insert_of_mem _ ⟨ha, show a < n+1 by omega⟩, b, hb, e⟩
    have he := (count_step S (show n ≤ q by omega)).2
    rw [hc] at he
    have hq' : α * ↑(n+1) < count S q :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) h₀) hq
    have hu' : (q : ℝ) ≤ n + 1 + (M : ℝ) := by exact_mod_cast hu
    linarith [(count_step (greedy α B + B) (Nat.le_succ n)).1]

theorem greedy_density {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    {B : Set ℕ} (hf : B.Finite) (hz : 0 ∈ B) :
    HasDensity (greedy α B + B) α := by
  obtain ⟨M, hM⟩ := hf.bddAbove
  apply density_of_bounded_error (C := M + 1)
  intro n
  exact ⟨greedy_lower h₀ h₁ hz (M := M) hM n, by linarith [greedy_fits h₀ B n]⟩

/-- Starting at any cutoff c, the next accepted integer is exactly the
least candidate compatible with the prefix below c. Taking c = 0 gives
(1), and taking c = aₘ + 1 gives (2). -/
theorem successive_minimum {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1)
    {B : Set ℕ} (hf : B.Finite) (hz : 0 ∈ B) (c : ℕ) :
    ∃ n : ℕ, IsLeast {x | c ≤ x ∧ x ∈ greedy α B} n ∧
      IsLeast {x | c ≤ x ∧ fits α B (insert x (before (greedy α B) c))} n := by
  have hex : ∃ n : ℕ, c ≤ n ∧ n ∈ greedy α B := by
    by_contra! h
    obtain ⟨M, hM⟩ := hf.bddAbove
    obtain ⟨r, hr⟩ := exists_nat_gt ((c + (M : ℝ) + (M + 1)) / α)
    have hu : count (greedy α B + B) r ≤ c + (M : ℝ) := by
      clear hr
      induction r with
      | zero => simp; positivity
      | succ r ih =>
        by_cases he : r+1 ≤ c+M
        · have hc := (count_step (greedy α B + B) (Nat.zero_le (r+1))).2
          have he' : (↑(r+1) : ℝ) ≤ c + (M : ℝ) := by exact_mod_cast he
          simp only [count_zero, Nat.cast_zero] at hc
          linarith
        · have hn : r+1 ∉ greedy α B + B := by
            intro hm
            obtain ⟨a, ha, b, hb, e⟩ := Set.mem_add.mp hm
            have hb' : b ≤ M := hM hb
            exact h a (by omega) ha
          rw [count_succ, ite_eq_right hn, add_zero]
          exact ih
    linarith [greedy_lower h₀.le h₁ hz (M := M) hM r, (div_lt_iff₀' h₀).mp hr]
  let n := Nat.find hex
  obtain ⟨hcn, hn⟩ := Nat.find_spec hex
  have hp (x : ℕ) (hl : c ≤ x) (hu : x ≤ n) :
      before (greedy α B) x = before (greedy α B) c := by
    ext a
    change (a ∈ greedy α B ∧ a < x) ↔ a ∈ greedy α B ∧ a < c
    refine ⟨fun ⟨ha, ha'⟩ => ⟨ha, ?_⟩, fun ⟨ha, ha'⟩ => ⟨ha, by omega⟩⟩
    by_contra! hca
    exact (not_lt_of_ge (Nat.find_min' hex ⟨hca, ha⟩)) (ha'.trans_le hu)
  refine ⟨n, ⟨⟨hcn, hn⟩, fun _ hx => Nat.find_min' hex hx⟩, ⟨hcn, ?_⟩, ?_⟩
  · rw [← hp n hcn le_rfl]
    exact (greedy_test _ _ _).mp hn
  · rintro x ⟨hx, hf'⟩
    by_contra! hxn
    rw [← hp x hx hxn.le] at hf'
    exact Nat.find_min hex hxn ⟨hx, (greedy_test _ _ _).mpr hf'⟩

/-- The exact back-shift of A in Lemma 3.1. Dropping its negative terms
can only change the initial segment below min B + max B. -/
theorem shift_back {B : Set ℕ} (hf : B.Finite) {m : ℕ} (hm : ∀ b ∈ B, m ≤ b)
    {A : Set ℕ} {α : ℝ} (h : HasDensity (A + ((fun b => b-m) '' B)) α) :
    HasDensity ({a | a+m ∈ A} + B) α := by
  obtain ⟨M, hM⟩ := hf.bddAbove
  apply h.congr
  filter_upwards [Filter.eventually_ge_atTop (m+M)] with x hx
  rw [Set.mem_add, Set.mem_add]
  constructor
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, he⟩
    change a + (b-m) = x at he
    have h₁ : b ≤ M := hM hb
    have h₂ := hm b hb
    exact ⟨a-m, show a-m+m ∈ A by rwa [Nat.sub_add_cancel (by omega)], b, hb, by omega⟩
  · rintro ⟨a, ha, b, hb, he⟩
    exact ⟨a+m, ha, b-m, ⟨b, hb, rfl⟩, by rw [add_assoc, Nat.add_sub_of_le (hm b hb), he]⟩

theorem greedy_solve {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    {B : Set ℕ} (hf : B.Finite) (hne : B.Nonempty) :
    ∃ A : Set ℕ, HasDensity (A + B) α := by
  let m := Nat.find hne
  let C := (fun b => b-m) '' B
  have hz : 0 ∈ C := ⟨m, Nat.find_spec hne, Nat.sub_self _⟩
  exact ⟨_, shift_back hf (m := m) (fun _ hb => Nat.find_min' hne hb)
    (greedy_density h₀ h₁ (hf.image _) hz)⟩

end Complements.Paper
