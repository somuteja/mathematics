module

public import Tupper.Address

/-!
Theorem 1 of Somu and Mishra. There are d+1 coordinates, indexed from zero.
A colour i : Fin m has the one-based number i.val + 1 in the paper.
-/
@[expose] public section
namespace Tupper
open Finset
noncomputable section

variable {d m : ℕ}

abbrev Point (d : ℕ) := Fin (d+1) → ℝ
abbrev Cell (d : ℕ) := Fin (d+1) → ℤ
abbrev Shape (d : ℕ) := Fin (d+1) → ℕ

/-- Subtract the vertical shift before checking the window. -/
def unshift (k : ℕ) (x : Point d) : Point d :=
  fun j => if j = Fin.last d then x j - k else x j

def window (A : Shape d) (k : ℕ) : Set (Point d) :=
  {x | ∀ j, unshift k x j ∈ Set.Ico (0 : ℝ) (A j)}

def voxel (k : ℕ) (x : Point d) : Cell d := fun j => ⌊unshift k x j⌋

theorem voxel_mem {A : Shape d} {k : ℕ} {x : Point d} :
    voxel k x ∈ grid A ↔ x ∈ window A k := by
  simp only [grid, window, Set.mem_ofPred_eq, Set.mem_Ico, voxel, Int.floor_nonneg,
    Int.floor_lt, Int.cast_natCast]

/-- The formula uses a remainder in the last coordinate. It has no image or shift parameter. -/
def probe (R : ℕ) (x : Point d) : Cell d :=
  fun j => if j = Fin.last d then ⌊x j⌋ % (R : ℤ) else ⌊x j⌋

def formula (R i : ℕ) (x : Point d) : ℤ :=
  bit ((⌊x (Fin.last d) / R⌋ : ℝ) * (2 : ℝ) ^ (-address R (probe R x) i))

variable {A : Shape d} {S : Fin m → Set (Cell d)}

/-- The integer multiplying R in (5). Finiteness follows from the box bounds. -/
def payload (hS : ∀ i, S i ⊆ grid A) : ℕ :=
  ∑ i : Fin m, ∑ v ∈ ((grid_finite A).subset (hS i)).toFinset,
    (2 : ℕ) ^ (address (radix A m) v (i.val + 1)).toNat

/-- Equation (5), allowing k = 0 when all the sets are empty. -/
def shift (hS : ∀ i, S i ⊆ grid A) : ℕ := radix A m * payload hS

/-- Lemma 2, with the sum from (5). -/
theorem lemma2 (hm : 0 < m) (hS : ∀ i, S i ⊆ grid A) {y : ℝ}
    (hy : y - shift hS ∈ Set.Ico (0 : ℝ) (A (Fin.last d))) :
    ⌊y / radix A m⌋ = (payload hS : ℤ) ∧
      ⌊y⌋ % (radix A m : ℤ) = ⌊y - shift hS⌋ :=
  block ⟨hy.1, hy.2.trans (Nat.cast_lt.mpr (side_lt hm _))⟩

private theorem digits_valid (hm : 0 < m) {v : Cell d} (hv : v ∈ grid A) (j : Fin (d+1)) :
    v j ∈ Set.Ico (0 : ℤ) (radix A m) :=
  ⟨(hv j).1, (hv j).2.trans (Nat.cast_lt.mpr (side_lt hm j))⟩

private theorem colour_valid (ha : ∀ j, 0 < A j) (i : Fin m) :
    (i.val : ℤ) + 1 ∈ Set.Ico (0 : ℤ) (radix A m) := by
  have := colours_lt ha m
  constructor <;> omega

/-- Reading a single bit recovers membership in precisely the requested layer. -/
theorem read_payload (hm : 0 < m) (ha : ∀ j, 0 < A j) (hS : ∀ i, S i ⊆ grid A)
    (i : Fin m) {v : Cell d} (hv : v ∈ grid A) :
    (1 : ℝ) / 2 < (bit ((payload hS : ℝ) *
      (2 : ℝ) ^ (-address (radix A m) v (i.val + 1))) : ℝ) ↔ v ∈ S i := by
  let pairs : Finset (Σ _ : Fin m, Cell d) :=
    univ.sigma (fun j => ((grid_finite A).subset (hS j)).toFinset)
  let e := fun p : (Σ _ : Fin m, Cell d) => address (radix A m) p.2 (p.1.val + 1)
  have mem (p : Σ _ : Fin m, Cell d) : p ∈ pairs ↔ p.2 ∈ S p.1 := by
    simp [pairs]
  have valid (p : Σ _ : Fin m, Cell d) (hp : p ∈ pairs) := hS p.1 ((mem p).mp hp)
  have hn : ∀ p ∈ pairs, 0 ≤ e p := by
    intro p hp
    exact address_nonneg (fun j => (valid p hp j).1) (colour_valid ha p.1).1
  have eq (p q : Σ _ : Fin m, Cell d) (hp : p.2 ∈ grid A) (hq : q.2 ∈ grid A)
      (h : e p = e q) : p = q := by
    obtain ⟨hc, hw⟩ := address_inj (digits_valid hm hp) (digits_valid hm hq)
      (colour_valid ha p.1) (colour_valid ha q.1) h
    exact Sigma.ext (Fin.ext (by omega)) (heq_of_eq hw)
  have hi : Set.InjOn e ↑pairs :=
    fun p hp q hq h => eq p q (valid p hp) (valid q hq) h
  have hsum : payload hS = ∑ p ∈ pairs, (2 : ℕ) ^ (e p).toNat := by
    unfold pairs
    rw [sum_sigma]
    rfl
  rw [hsum, read_sum pairs e hn hi]
  constructor
  · rintro ⟨p, hp, he⟩
    have h := eq p ⟨i, v⟩ (valid p hp) hv he
    rw [h] at hp
    exact (mem _).mp hp
  · intro h
    exact ⟨⟨i, v⟩, (mem _).mpr h, rfl⟩

/-- The points painted with the colour indexed by i in a given window. -/
def graph (A : Shape d) (k : ℕ) (i : Fin m) : Set (Point d) :=
  {x | (1 : ℝ) / 2 < (formula (radix A m) (i.val + 1) x : ℝ) ∧ x ∈ window A k}

/-- The set equality holds separately for every layer, even in case of overlap. -/
theorem graph_eq (hm : 0 < m) (ha : ∀ j, 0 < A j) (hS : ∀ i, S i ⊆ grid A)
    (i : Fin m) :
    graph A (shift hS) i = {x | voxel (shift hS) x ∈ S i} := by
  ext x
  have test (hx : x ∈ window A (shift hS)) :
      (1 : ℝ) / 2 < (formula (radix A m) (i.val + 1) x : ℝ) ↔
        voxel (shift hS) x ∈ S i := by
    obtain ⟨hq, hr⟩ := lemma2 hm hS (y := x (Fin.last d)) (by
      simpa [unshift] using hx (Fin.last d))
    have hp : probe (radix A m) x = voxel (shift hS) x := by
      funext j
      by_cases hj : j = Fin.last d
      · subst j
        simpa [probe, voxel, unshift] using hr
      · simp [probe, voxel, unshift, hj]
    rw [formula, hp, hq, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    exact read_payload hm ha hS i (voxel_mem.mpr hx)
  constructor
  · rintro ⟨ht, hx⟩
    exact (test hx).mp ht
  · intro h
    have hx := voxel_mem.mp (hS i h)
    exact ⟨(test hx).mpr h, hx⟩

/-- Theorem 1 with the explicit witness (5). The proof works in every positive
dimension and does not need disjointness for the individual equalities. -/
theorem theorem1 (hm : 0 < m) (ha : ∀ j, 0 < A j) (hS : ∀ i, S i ⊆ grid A) :
    ∃ k : ℕ, k = radix A m * payload hS ∧ ∀ i : Fin m,
      {x : Point d | (1 : ℝ) / 2 < (formula (radix A m) (i.val + 1) x : ℝ) ∧
        x ∈ window A k} = {x | voxel k x ∈ S i} :=
  ⟨shift hS, rfl, graph_eq hm ha hS⟩

/-- For an object with disjoint colour layers, there is no overpainting and
the union is exactly the specified object, with blank cells left blank. -/
theorem coloured_object (hm : 0 < m) (ha : ∀ j, 0 < A j) (hS : ∀ i, S i ⊆ grid A)
    (hd : Pairwise (fun i j => Disjoint (S i) (S j))) :
    Pairwise (fun i j : Fin m =>
      Disjoint (graph A (shift hS) i) (graph A (shift hS) j)) ∧
    (⋃ i : Fin m, graph A (shift hS) i) =
      {x | voxel (shift hS) x ∈ ⋃ i, S i} := by
  constructor
  · intro i j hij
    rw [graph_eq hm ha hS, graph_eq hm ha hS]
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hd hij) hi hj
  · ext x
    simp only [Set.mem_iUnion, graph_eq hm ha hS, Set.mem_ofPred_eq]

end
end Tupper
