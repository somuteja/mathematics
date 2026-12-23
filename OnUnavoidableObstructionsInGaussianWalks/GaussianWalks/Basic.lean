module

public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Gaussian integers in Cartesian coordinates, with finite walks in a prescribed set. -/
namespace GaussianWalks

abbrev Point := ℤ × ℤ

def Step (p q : Point) : Prop :=
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) ∨
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2))

theorem step_iff (p q : Point) :
    Step p q ↔ (q.1 - p.1)^2 + (q.2 - p.2)^2 = 1 := by
  unfold Step
  constructor
  · rintro (⟨h, h'|h'⟩|⟨h, h'|h'⟩) <;> simp only [← h', h] <;> ring
  · intro h
    have hx : -1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ 1 := by
      constructor <;> by_contra! hw <;> nlinarith [sq_nonneg (q.2 - p.2)]
    have hy : -1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ 1 := by
      constructor <;> by_contra! hw <;> nlinarith [sq_nonneg (q.1 - p.1)]
    have he : (q.1 - p.1)^2 = 0 ∨ (q.2 - p.2)^2 = 0 := by
      have := sq_nonneg (q.2 - p.2)
      have := sq_nonneg (q.1 - p.1)
      omega
    simp only [sq_eq_zero_iff] at he
    have hn : ¬(q.1 = p.1 ∧ q.2 = p.2) := by
      rintro ⟨a,b⟩
      simp [a,b] at h
    omega

inductive Route (S : Set Point) : Point → Point → Prop
  | start {a} : a ∈ S → Route S a a
  | next {a b c} : Route S a b → Step b c → c ∈ S → Route S a c

variable {S T : Set Point} {a b c : Point}

theorem Route.ends (p : Route S a b) : a ∈ S ∧ b ∈ S := by
  induction p with
  | start h => exact ⟨h,h⟩
  | next _ _ h ih => exact ⟨ih.1,h⟩

theorem Route.mono (p : Route S a b) (h : S ⊆ T) : Route T a b := by
  induction p with
  | start ha => exact .start (h ha)
  | next _ s hc ih => exact .next ih s (h hc)

theorem Route.trans (p : Route S a b) (q : Route S b c) : Route S a c := by
  induction q with
  | start => exact p
  | next _ s h ih => exact .next ih s h

theorem Route.symm (p : Route S a b) : Route S b a := by
  induction p with
  | start h => exact .start h
  | next p s h ih =>
    exact ((Route.start h).next (by unfold Step at *; tauto) p.ends.2).trans ih

def shift (d : ℤ) (p : Point) : Point := (p.1+d,p.2)

theorem Route.shifted (p : Route S a b) (d : ℤ) :
    Route (shift d '' S) (shift d a) (shift d b) := by
  induction p with
  | start h => exact .start ⟨_,h,rfl⟩
  | next _ s h ih =>
    exact .next ih (by simp only [Step,shift] at *; omega) ⟨_,h,rfl⟩

def Has (S : Set Point) (n : ℤ) : Prop :=
  ∃ p ∈ S, shift n p ∈ S

/-- The set of positive unavoidable differences. -/
def A (n : ℕ) : Set ℕ := {d | 0 < d ∧ ∀ (S : Set Point) (p : Point),
    Route S p (shift n p) → Has S d}

def Walk (z : ℕ → Point) (l : ℕ) : Prop := ∀ i < l, Step (z i) (z (i+1))

def trace (z : ℕ → Point) (l : ℕ) : Set Point := {p | ∃ i ≤ l, z i = p}

theorem Route.sequence (p : Route S a b) :
    ∃ z l, Walk z l ∧ z 0 = a ∧ z l = b ∧ trace z l ⊆ S := by
  induction p with
  | start h =>
    exact ⟨fun _ => _,0,by simp [Walk],rfl,rfl,by rintro x ⟨i,_,rfl⟩; exact h⟩
  | @next b c p s hc ih =>
    obtain ⟨z,l,w,ha,hb,h⟩ := ih
    refine ⟨fun i => if i ≤ l then z i else c,l+1,?_,by simp [ha],by simp,?_⟩
    · intro i hi
      by_cases e : i = l
      · subst i; simpa [hb] using s
      · simpa [show i ≤ l by omega, show i + 1 ≤ l by omega] using w i (by omega)
    · rintro x ⟨i,_,rfl⟩
      dsimp
      split
      · exact h ⟨i,by assumption,rfl⟩
      · exact hc

theorem Walk.route {z l} (w : Walk z l) {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l) :
    Route (trace z l) (z i) (z j) := by
  have initial (t) (ht : t ≤ l) : Route (trace z l) (z 0) (z t) := by
    induction t with
    | zero => exact .start ⟨0,ht,rfl⟩
    | succ t ih => exact .next (ih (by omega)) (w t ht) ⟨_,ht,rfl⟩
  exact (initial i hi).symm.trans (initial j hj)

theorem mem_A_iff_sequence {n d : ℕ} (hd : 0 < d) :
    d ∈ A n ↔ ∀ z l, Walk z l → Has (trace z l) n → Has (trace z l) d := by
  constructor
  · rintro h z l w ⟨p,⟨i,hi,rfl⟩,j,hj,he⟩
    exact h.2 _ _ (he ▸ w.route hi hj : Route _ (z i) (shift n (z i)))
  · intro h
    refine ⟨hd,fun S p r => ?_⟩
    obtain ⟨z,l,w,ha,hb,hs⟩ := r.sequence
    obtain ⟨x,hx,hy⟩ := h z l w ⟨p,⟨0,by omega,ha⟩,l,le_rfl,hb⟩
    exact ⟨x,hs hx,hs hy⟩

end GaussianWalks
