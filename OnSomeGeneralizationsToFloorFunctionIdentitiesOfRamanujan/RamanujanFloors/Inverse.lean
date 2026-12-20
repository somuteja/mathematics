module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith

/-! Section 3. Bounds on inverse images are stated directly on pairs of preimages.
This avoids totalizing the inverse outside the range of the function. -/
@[expose] public section
namespace RamanujanFloors

/-- A floor changes precisely when the interval crosses an integer. -/
theorem floor_constant {u v : ℝ} (h : u ≤ v)
    (avoid : ∀ c : ℤ, u < c → (c : ℝ) ≤ v → False) : ⌊u⌋ = ⌊v⌋ := by
  refine le_antisymm (Int.floor_mono h) (le_of_not_gt fun hc => ?_)
  exact avoid ⌊v⌋ (Int.floor_lt.mp hc) (Int.floor_le _)

/-- Integrality and the forbidden residue interval on positive integer arguments. -/
def Avoids (f : ℝ → ℝ) (m a b : ℤ) : Prop :=
  ∀ c : ℤ, 0 < c → ∃ z : ℤ, f c = z ∧ ∀ y : ℤ, a ≤ y → y ≤ b → ¬ z ≡ y [ZMOD m]

private theorem outside {f : ℝ → ℝ} {m a b c : ℤ} (h : Avoids f m a b) (hc : 0 < c)
    (n : ℤ) (lo : ((n*m+a-1 : ℤ) : ℝ) < f c) (hi : f c < ((n*m+b+1 : ℤ) : ℝ)) :
    False := by
  obtain ⟨z,hz,he⟩ := h c hc
  rw [hz] at lo hi
  have hl : n*m+a-1 < z := by exact_mod_cast lo
  have hh : z < n*m+b+1 := by exact_mod_cast hi
  exact he (z-n*m) (by omega) (by omega) (Int.modEq_iff_dvd.mpr ⟨-n, by ring⟩)

/-- Theorem 1, increasing case. The lower preimage must be nonnegative
if only positive integer arguments are tested. -/
theorem theorem1_increasing {S : Set ℝ} {f : ℝ → ℝ} {m a b : ℤ}
    (hS : ∀ c : ℤ, 0 < c → (c : ℝ) ∈ S)
    (hf : StrictMonoOn f S) (h : Avoids f m a b)
    (n : ℤ) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (hu0 : 0 ≤ u)
    (lo : ((n*m+a-1 : ℤ) : ℝ) ≤ f u) (ord : f u ≤ f v)
    (hi : f v ≤ ((n*m+b : ℤ) : ℝ)) : ⌊u⌋ = ⌊v⌋ := by
  refine floor_constant ((hf.le_iff_le hu hv).mp ord) fun c hc hd => ?_
  have hp : 0 < c := by exact_mod_cast hu0.trans_lt hc
  apply outside h hp n (lo.trans_lt (hf hu (hS c hp) hc))
  apply ((hf.monotoneOn (hS c hp) hv hd).trans hi).trans_lt
  push_cast; linarith

/-- Theorem 1, decreasing case, with the preimages ordered u ≤ v. -/
theorem theorem1_decreasing {S : Set ℝ} {f : ℝ → ℝ} {m a b : ℤ}
    (hS : ∀ c : ℤ, 0 < c → (c : ℝ) ∈ S)
    (hf : StrictAntiOn f S) (h : Avoids f m a b)
    (n : ℤ) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (hu0 : 0 ≤ u)
    (lo : ((n*m+a : ℤ) : ℝ) ≤ f v) (ord : f v ≤ f u)
    (hi : f u ≤ ((n*m+b+1 : ℤ) : ℝ)) : ⌊u⌋ = ⌊v⌋ := by
  refine floor_constant ((hf.le_iff_ge hv hu).mp ord) fun c hc hd => ?_
  have hp : 0 < c := by exact_mod_cast hu0.trans_lt hc
  apply outside h hp n _ ((hf hu (hS c hp) hc).trans_le hi)
  apply lt_of_lt_of_le _ (lo.trans (hf.antitoneOn (hS c hp) hv hd))
  push_cast; linarith

/-- Failure of the printed version for S = ℝ, n = a = b = 1 and m = 2.
The only required inverse images are those of 2 and 3. -/
theorem theorem1_counterexample :
    ∃ f : ℝ → ℝ, StrictMono f ∧ Avoids f 2 1 1 ∧
      ∃ u v : ℝ, f u = 2 ∧ f v = 3 ∧ ⌊u⌋ ≠ ⌊v⌋ := by
  refine ⟨fun x => x + 4 + max x 0, ?_, ?_, -2, -1, by norm_num, by norm_num, by norm_num⟩
  · intro x y h
    exact add_lt_add_of_lt_of_le (by linarith) (max_le_max h.le le_rfl)
  · intro c hc
    refine ⟨c + 4 + c, ?_, ?_⟩
    · push_cast
      rw [max_eq_left (by exact_mod_cast hc.le)]
    · intro y hy hy'
      unfold Int.ModEq
      omega

/-- A useful local version: only integers between the two roots matter. -/
private theorem root_gap {u v : ℝ} {k : ℕ} {L H : ℤ} (a b : ℕ) (ha : 0 < a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hk : 0 < k)
    (hu' : u^k = L) (hv' : v^k = H)
    (noPow : ∀ z : ℤ, L < z^k → z^k ≤ H → False) :
    ⌊((b : ℝ) + u) / a⌋ = ⌊((b : ℝ) + v) / a⌋ := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  refine floor_constant (by gcongr) fun c hc hd => ?_
  rw [div_lt_iff₀ ha'] at hc
  rw [le_div_iff₀ ha'] at hd
  let z : ℤ := c*a-b
  have lo : u < (z : ℝ) := by unfold z; push_cast; linarith
  have hi : (z : ℝ) ≤ v := by unfold z; push_cast; linarith
  have h1 := pow_lt_pow_left₀ lo hu hk.ne'
  have h2 := pow_le_pow_left₀ (hu.trans lo.le) hi k
  rw [hu'] at h1
  rw [hv'] at h2
  exact noPow z (by exact_mod_cast h1) (by exact_mod_cast h2)

open Real

/-- Corollary 6. No lower bound on n is necessary. -/
theorem corollary6 (a b n j : ℕ) (ha : 0 < a) (hj : 1 ≤ j) (hj' : j ≤ 3) :
    ⌊((b : ℝ) + √(4*n+1)) / a⌋ = ⌊((b : ℝ) + √(4*n+j)) / a⌋ := by
  apply root_gap (k := 2) (L := 4*n+1) (H := 4*n+j) a b ha (sqrt_nonneg _)
    (sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_left hj (4*n))) (by decide)
    (by rw [sq_sqrt (by positivity)]; push_cast; rfl)
    (by rw [sq_sqrt (by positivity)]; push_cast; rfl)
  intro z h₁ h₂
  have h : z ≡ z % 4 [ZMOD 4] := by simp [Int.ModEq]
  have e := h.pow 2
  unfold Int.ModEq at e
  have := Int.emod_nonneg z (by decide : (4 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 4)
  interval_cases z % 4 <;> norm_num at e <;> omega

/-- Corollary 7. The parameter j covers every term of the equality chain. -/
theorem corollary7 (a b n j : ℕ) (ha : 0 < a) (hj : 1 ≤ j) (hj' : j ≤ 7) :
    ⌊((b : ℝ) + (9*(n : ℝ)+1)^((3 : ℝ)⁻¹)) / a⌋ =
    ⌊((b : ℝ) + (9*(n : ℝ)+j)^((3 : ℝ)⁻¹)) / a⌋ := by
  have cube (x : ℝ) (hx : 0 ≤ x) : (x^((3 : ℝ)⁻¹))^3 = x := by
    simpa using rpow_inv_natCast_pow hx (by decide : (3 : ℕ) ≠ 0)
  apply root_gap (k := 3) (L := 9*n+1) (H := 9*n+j) a b ha (by positivity)
    (rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_left hj (9*n))
      (by positivity)) (by decide)
    (by rw [cube _ (by positivity)]; push_cast; rfl)
    (by rw [cube _ (by positivity)]; push_cast; rfl)
  intro z h₁ h₂
  have h : z ≡ z % 9 [ZMOD 9] := by simp [Int.ModEq]
  have e := h.pow 3
  unfold Int.ModEq at e
  have := Int.emod_nonneg z (by decide : (9 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 9)
  interval_cases z % 9 <;> norm_num at e <;> omega

theorem ramanujan2 (n : ℕ) :
    ⌊1 / 2 + √((n : ℝ) + 1 / 2)⌋ = ⌊1 / 2 + √((n : ℝ) + 1 / 4)⌋ := by
  have h := (corollary6 2 1 n 2 (by decide) (by decide) (by decide)).symm
  push_cast at h
  rw [show 4*(n : ℝ)+2 = 4*(n+1/2 : ℝ) by ring,
      show 4*(n : ℝ)+1 = 4*(n+1/4 : ℝ) by ring,
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √4 = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]] at h
  convert h using 2 <;> ring

/-- The decreasing version also fails without the extra condition.
Here n = 1 and m = a = b = 2. -/
theorem theorem1_decreasing_counterexample :
    ∃ f : ℝ → ℝ, StrictAnti f ∧ Avoids f 2 2 2 ∧
      ∃ u v : ℝ, f u = 4 ∧ f v = 5 ∧ ⌊u⌋ ≠ ⌊v⌋ := by
  refine ⟨fun x => 3 - x - max x 0, ?_, ?_, -1, -2, by norm_num, by norm_num, by norm_num⟩
  · intro x y h
    have := max_le_max h.le (le_refl (0 : ℝ))
    dsimp
    linarith
  · intro c hc
    refine ⟨3 - c - c, ?_, ?_⟩
    · push_cast
      rw [max_eq_left (by exact_mod_cast hc.le)]
    · intro y hy hy'
      unfold Int.ModEq
      omega

end RamanujanFloors
