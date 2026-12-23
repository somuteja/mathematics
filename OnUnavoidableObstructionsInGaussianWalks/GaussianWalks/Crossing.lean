module

public import GaussianWalks.Basic

@[expose] public section

/-! Two disjoint lattice paths in a half-plane cannot have interlaced endpoints on
its boundary. The proof telescopes the signed crossings of vertical rays. -/
namespace GaussianWalks

private def side (p q : Point) : ℤ := if p.1 ≤ q.1 then 1 else 0

private def F (p p' q : Point) : ℤ :=
  if q.2 ≤ p.2 then side p' q - side p q else 0

private def G (p q q' : Point) : ℤ :=
  if q.2 < p.2 then side p q' - side p q else 0

set_option maxHeartbeats 800000 in
private theorem square {p p' q q' : Point} (s : Step p p') (t : Step q q')
    (h₁ : p ≠ q) (h₂ : p ≠ q') (h₃ : p' ≠ q) (h₄ : p' ≠ q') :
    F p p' q' - F p p' q = G p' q q' - G p q q' := by
  simp only [Ne, Prod.ext_iff, Step, F, G, side] at *
  split_ifs <;> omega

variable {S T : Set Point} {a b c e : Point}

private theorem potential (p : Route S a b) :
    ∃ w : Point → ℤ,
      (∀ q, (∀ x ∈ S, q.2 ≤ x.2) → w q = side b q - side a q) ∧
      ∀ q q', Step q q' → q ∉ S → q' ∉ S →
        w q' - w q = G b q q' - G a q q' := by
  induction p with
  | start h => exact ⟨fun _ => 0,by simp,by simp⟩
  | @next x y p s hy ih =>
    obtain ⟨w,hw,h⟩ := ih
    refine ⟨fun q => w q + F x y q,?_,?_⟩
    · intro q hq
      dsimp only
      rw [hw q hq,F,ite_eq_left (hq x p.ends.2)]
      ring
    · intro q q' t hq hq'
      have hs := square s t (fun he => hq (he ▸ p.ends.2)) (fun he => hq' (he ▸ p.ends.2))
        (fun he => hq (he ▸ hy)) (fun he => hq' (he ▸ hy))
      linarith [h q q' t hq hq']

theorem crossing (p : Route S a b) (q : Route T c e) (y : ℤ)
    (hs : ∀ x ∈ S, y ≤ x.2) (ht : ∀ x ∈ T, y ≤ x.2)
    (ha : a.2 = y) (hb : b.2 = y) (hc : c.2 = y) (he : e.2 = y)
    (h₁ : a.1 < c.1) (h₂ : c.1 < b.1) (h₃ : b.1 < e.1) :
    ∃ x ∈ T, x ∈ S := by
  by_contra! hn
  obtain ⟨w,hw,h⟩ := potential p
  have constant {u v} (r : Route T u v) : w v = w u := by
    induction r with
    | start => rfl
    | @next x z r t hz ih =>
      have hh := h x z t (hn _ r.ends.2) (hn _ hz)
      have hx := ht _ r.ends.2
      simp only [G,ha,hb,ite_eq_right (not_lt.mpr hx)] at hh
      omega
  have hce := constant q
  rw [hw _ (he.symm ▸ hs),hw _ (hc.symm ▸ hs)] at hce
  simp only [side] at hce
  split_ifs at hce <;> omega

end GaussianWalks
