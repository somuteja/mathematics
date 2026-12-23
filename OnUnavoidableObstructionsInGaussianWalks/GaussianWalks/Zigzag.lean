module

public import GaussianWalks.Forced

@[expose] public section

/-! The two zigzags of Lemma 2.3, encoded by a single function of height and
residue. The parameter e = 0 or 1 selects the parity. -/
namespace GaussianWalks

private theorem line {S : Set Point} (f : ℤ → Point)
    (step : ∀ i, Step (f i) (f (i+1))) {a b : ℤ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → f i ∈ S) : Route S (f a) (f b) := by
  suffices ∀ t : ℕ, a + t ≤ b → Route S (f a) (f (a+t)) by
    simpa only [show a + ((b-a).toNat : ℤ) = b by omega] using this (b-a).toNat (by omega)
  intro t
  induction t with
  | zero => intro _; simpa using Route.start (h a le_rfl hab)
  | succ t ih =>
    intro ht
    rw [Nat.cast_succ, ← add_assoc]
    exact .next (ih (by omega)) (step _) (h _ (by omega) (by omega))

private theorem horizontal {S : Set Point} {y a b : ℤ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → (x,y) ∈ S) : Route S (a,y) (b,y) :=
  line (fun x => (x,y)) (by simp [Step]) hab h

private theorem vertical {S : Set Point} {x a b : ℤ} (hab : a ≤ b)
    (h : ∀ y, a ≤ y → y ≤ b → (x,y) ∈ S) : Route S (x,a) (x,b) :=
  line (fun y => (x,y)) (by simp [Step]) hab h

/-- Start at the column indexed by the absolute offset (adjusted for parity).
At an upper or lower turn, clamp the index to the height of the turn. -/
def column (d e r y : ℤ) : ℤ :=
  max (-y) (min (max r (-r-e)) (d+1-y + if r < 0 then 1 else 0))

def envelope (d e : ℤ) : Set Point :=
  {p | ∃ r : ℤ, -d ≤ 2*r+e ∧ 2*r+e < d ∧ p.1 = column d e r p.2 * d + r}

theorem envelope_avoids (d e : ℤ) (hd : 0 < d) : ¬Has (envelope d e) d := by
  rintro ⟨⟨x,y⟩,⟨r,hr,hr',hx⟩,s,hs,hs',hx'⟩
  dsimp [shift] at hx hx'
  have he : (column d e s y - column d e r y - 1)*d = r-s := by linarith
  have hz : column d e s y - column d e r y - 1 = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn|hn
    · nlinarith [show column d e s y - column d e r y - 1 ≤ -1 by omega]
    · nlinarith [show column d e s y - column d e r y - 1 ≥ 1 by omega]
  rw [hz,zero_mul] at he
  obtain rfl : r = s := by omega
  omega

variable {d e : ℤ}

private theorem onRow (i r x y : ℤ) (hr : -d ≤ 2*r+e) (hr' : 2*r+e < d)
    (hi : column d e r y = i) (hx : x = i*d+r) : (x,y) ∈ envelope d e :=
  ⟨r,hr,hr',by dsimp; rw [hi,hx]⟩

def right (d i : ℤ) := i*d+i
def left (d e i : ℤ) := i*d-i-e

variable (h₀ : 0 ≤ e) (h₁ : e ≤ 1)


/-- The paper's P₁ and P₂ (e = 0 and 1). Index the descending column T and
the lower connector U by their destination i, one more than in the paper.
U at i = 0 includes the extra point (-1,0) when e = 1. -/
inductive Segment (d e : ℤ) : Point → Prop
  | R {i y} : 0 ≤ i → 2*i+e < d → -i ≤ y → y ≤ d+1-i → Segment d e (right d i,y)
  | S {i x} : 0 ≤ i → 2*(i+1)+e ≤ d → right d i ≤ x → x ≤ left d e (i+1) →
      Segment d e (x,d+1-i)
  | T {i y} : 1 ≤ i → 2*i+e ≤ d → -i ≤ y → y ≤ d+2-i → Segment d e (left d e i,y)
  | U {i x} : 0 ≤ i → 2*i+e < d → left d e i ≤ x → x ≤ right d i → Segment d e (x,-i)

def zigzag (d e : ℤ) : Set Point := {p | Segment d e p}

include h₀ h₁

theorem zigzag_subset : zigzag d e ⊆ envelope d e := by
  intro p h
  cases h with
  | @R i y hi hb hy hy' =>
    apply onRow i i _ _ (by omega) (by omega) _ rfl
    unfold column; split <;> omega
  | @T i y hi hb hy hy' =>
    apply onRow i (-i-e) _ _ (by omega) (by omega) _ (by unfold left; omega)
    unfold column; split <;> omega
  | @U i x hi hb hx hx' =>
    unfold left at hx
    unfold right at hx'
    apply onRow i (x-i*d) _ _ (by omega) (by omega) _ (by omega)
    unfold column; split <;> omega
  | @S i x hi hb hx hx' =>
    unfold left at hx'
    rw [add_mul,one_mul] at hx'
    unfold right at hx
    by_cases b : 2*(x-i*d)+e < d
    · apply onRow i (x-i*d) _ _ (by omega) b _ (by omega)
      unfold column; split <;> omega
    · apply onRow (i+1) (x-i*d-d) _ _ (by omega) (by omega) _ (by ring)
      unfold column; split <;> omega

theorem lemma_2_3 (hd : 0 < d) : ¬Has (zigzag d e) d := by
  rintro ⟨x,hx,hy⟩
  exact envelope_avoids d e hd ⟨x,zigzag_subset h₀ h₁ hx,zigzag_subset h₀ h₁ hy⟩

private theorem lower {i : ℤ} (hi : 0 ≤ i) (hb : 2*i+e < d) :
    Route (zigzag d e) (left d e i,0) (right d i,0) := by
  have h : Route (zigzag d e) (left d e i,-i) (right d i,-i) :=
    horizontal (by unfold left right; omega) fun _ hx hx' => Segment.U hi hb hx hx'
  refine Route.trans (Route.symm (vertical (by omega) ?_)) (h.trans (vertical (by omega) ?_))
  · intro y hy hy'
    by_cases hp : 1 ≤ i
    · exact Segment.T hp hb.le hy (by omega)
    rw [show y = -i by omega]
    exact h.ends.1
  · exact fun _ hy hy' => Segment.R hi hb hy (by omega)

private theorem upper {i : ℤ} (hi : 0 ≤ i) (hb : 2*(i+1)+e ≤ d) :
    Route (zigzag d e) (right d i,0) (left d e (i+1),0) := by
  have h : Route (zigzag d e) (right d i,d+1-i) (left d e (i+1),d+1-i) :=
    horizontal (by unfold left right; rw [add_mul,one_mul]; omega)
      fun _ hx hx' => Segment.S hi hb hx hx'
  refine Route.trans (vertical (by omega) ?_) (h.trans (Route.symm (vertical (by omega) ?_)))
  · exact fun _ hy hy' => Segment.R hi (by omega) (by omega) hy'
  · exact fun _ hy hy' => Segment.T (by omega) hb (by omega) (by omega)

theorem zigzag_route (hd : e < d) {i j : ℤ} (hi : 0 ≤ i) (hi' : 2*i+e < d)
    (hj : 0 ≤ j) (hj' : 2*j+e ≤ d) :
    Route (zigzag d e) (left d e j,0) (right d i,0) := by
  have reach (m : ℕ) (hm : 2*(m : ℤ)+e ≤ d) :
      Route (zigzag d e) (left d e 0,0) (left d e m,0) := by
    induction m with
    | zero => simpa using Route.start (lower h₀ h₁ le_rfl (by simpa using hd)).ends.1
    | succ m ih =>
      rw [Nat.cast_succ]
      exact ((ih (by omega)).trans (lower h₀ h₁ (by omega) (by omega))).trans
        (upper h₀ h₁ (by omega) (by omega))
  have reach' (m : ℤ) (hm : 0 ≤ m) (hm' : 2*m+e ≤ d) :
      Route (zigzag d e) (left d e 0,0) (left d e m,0) := by
    simpa [Int.toNat_of_nonneg hm] using reach m.toNat (by omega)
  exact ((reach' j hj hj').symm.trans (reach' i hi (by omega))).trans (lower h₀ h₁ hi hi')

end GaussianWalks
