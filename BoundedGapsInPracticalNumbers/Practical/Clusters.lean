module

public import Practical.Lifting
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section

open Nat Finset Filter
namespace Practical

/-- The explicit lengths in the paper. -/
def c : ℕ → ℕ
  | 0 => 0
  | i + 1 => 4 * 3 ^ c i

@[simp] lemma c_zero : c 0 = 0 := rfl
lemma c_succ (i : ℕ) : c (i+1) = 4 * 3^c i := rfl
theorem c_one : c 1 = 4 := by decide
theorem c_two : c 2 = 324 := by decide

theorem c_strictMono : StrictMono c := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [c_succ]
  exact (Nat.lt_pow_self (by decide : 1 < 3)).trans_le (Nat.le_mul_of_pos_left _ (by decide))

variable {i j n k r : ℕ}

lemma difference_step (h : i < n) :
    c (n+1) - c (i+1) = E (c n - c i) * 3^c i := by
  rw [c_succ, c_succ]
  unfold E
  rw [mul_assoc,Nat.sub_mul,one_mul,← pow_add,Nat.sub_add_cancel (c_strictMono h).le,
    Nat.mul_sub]

theorem difference_mem (h : i < n) : B (c n - c i) := by
  induction i generalizing n with
  | zero =>
    obtain _|n := n
    · omega
    rw [c_zero,Nat.sub_zero,c_succ]
    exact B.four.mul_pow (by decide) (by decide) _
  | succ i ih =>
    obtain _|n := n
    · omega
    have hi := Nat.lt_of_succ_lt_succ h
    rw [difference_step hi]
    exact (ih hi).E_mem.mul_pow (by decide)
      (le_trans (by decide) (E_ge_eight (ih hi).1)) _

theorem difference_practical (h : i < n) : IsPractical (c n - c i) :=
  (difference_mem h).practical

/-- Offsets measured from the left endpoint of a cluster of k+1 numbers. -/
def offsets (k : ℕ) := (range (k+1)).image fun i => c k - c i

lemma offsets_card (k : ℕ) : (offsets k).card = k+1 := by
  unfold offsets
  rw [Finset.card_image_of_injOn,card_range]
  intro i hi j hj he
  have h1 := c_strictMono.monotone (Nat.le_of_lt_succ (mem_range.mp hi))
  have h2 := c_strictMono.monotone (Nat.le_of_lt_succ (mem_range.mp hj))
  apply c_strictMono.injective
  change c k - c i = c k - c j at he
  omega

lemma offsets_le (k : ℕ) {d : ℕ} (hd : d ∈ offsets k) : d ≤ c k := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact Nat.sub_le _ _

lemma translate (hn : k < n) {d : ℕ} (hd : d ∈ offsets k) :
    IsPractical (c n - c k + d) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  have hik := Nat.le_of_lt_succ (mem_range.mp hi)
  have := c_strictMono.monotone hik
  have := c_strictMono hn
  rw [show c n - c k + (c k - c i) = c n - c i by omega]
  exact difference_practical (hik.trans_lt hn)

theorem endpoints_tendsto (k : ℕ) : Tendsto (fun n => c n - c k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b+c k)] with n hn
  have h : n ≤ c n := c_strictMono.id_le n
  omega

theorem infinitely_many_translates (k : ℕ) :
    {x : ℕ | ∀ d ∈ offsets k, IsPractical (x+d)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨n,hk,hb⟩ := ((eventually_gt_atTop k).and
    ((endpoints_tendsto k).eventually (eventually_gt_atTop b))).exists
  exact ⟨c n - c k,fun _ hd => translate hk hd,hb⟩

/-- Count actual practical numbers in the closed interval [x, x+L]. -/
noncomputable def intervalCount (x L : ℕ) : ℕ := by
  classical
  exact ((Icc x (x+L)).filter IsPractical).card

theorem intervals (hr : 1 ≤ r) :
    {x : ℕ | r ≤ intervalCount x (c (r-1))}.Infinite := by
  classical
  apply (infinitely_many_translates (r-1)).mono
  intro x hx
  change ∀ d ∈ offsets (r-1), IsPractical (x+d) at hx
  change r ≤ intervalCount x (c (r-1))
  unfold intervalCount
  have he : r = (offsets (r-1)).card := by rw [offsets_card]; omega
  refine le_trans he.le (card_le_card_of_injOn (x + ·) ?_ (add_right_injective x).injOn)
  intro d hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_right _ _,
    Nat.add_le_add_left (offsets_le _ hd) _⟩,hx d hd⟩

theorem practical_infinite : (Set.ofPred IsPractical).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  have h := difference_practical (show 0 < b+1 by omega)
  rw [c_zero,Nat.sub_zero] at h
  exact ⟨c (b+1),h,show b+1 ≤ c (b+1) from c_strictMono.id_le _⟩

/-- The increasing enumeration, indexed from zero. -/
noncomputable def P := Nat.nth IsPractical

theorem P_strictMono : StrictMono P := Nat.nth_strictMono practical_infinite

theorem P_practical (j : ℕ) : IsPractical (P j) :=
  Nat.nth_mem_of_infinite practical_infinite j

theorem P_surjective {x : ℕ} (h : IsPractical x) : ∃ j, P j = x := by
  classical
  exact ⟨Nat.count IsPractical x, Nat.nth_count h⟩

theorem P_zero : P 0 = 1 := by
  obtain ⟨j, hj⟩ := P_surjective B.one.practical
  have h := P_strictMono.monotone (Nat.zero_le j)
  have := (P_practical 0).1
  omega

/-- For n > k this counts the practical numbers strictly below the left endpoint. -/
noncomputable def startIndex (k n : ℕ) : ℕ := by
  classical
  exact Nat.count IsPractical (c n - c k)

lemma P_startIndex (hn : k < n) : P (startIndex k n) = c n - c k := by
  classical
  exact Nat.nth_count (difference_practical hn)

theorem startIndex_tendsto (k : ℕ) : Tendsto (startIndex k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_gt_atTop k,
    (endpoints_tendsto k).eventually (eventually_ge_atTop (P b))] with n hn hb
  apply P_strictMono.le_iff_le.mp
  rw [P_startIndex hn]
  exact hb

/-- Starting at the left endpoint, the next k practical numbers stay in the interval. -/
theorem cluster_index (hn : k < n) (hj : P j = c n - c k) : P (j+k) ≤ c n := by
  have hstep (i : ℕ) (hi : i ≤ k) : P (j+i) ≤ c n - c (k-i) := by
    induction i with
    | zero => simpa using hj.le
    | succ i ih =>
      rw [← Nat.add_assoc]
      apply (Nat.nth_add_one_le_iff practical_infinite
        (difference_practical (show k-(i+1) < n by omega))).mpr
      exact (ih (by omega)).trans_lt (Nat.sub_lt_sub_left
        (c_strictMono (show k-(i+1) < n by omega))
        (c_strictMono (show k-(i+1) < k-i by omega)))
  simpa using hstep k le_rfl

theorem frequently_small_gaps (k : ℕ) :
    ∃ᶠ j in atTop, P (j+k) - P j ≤ c k := by
  apply frequently_atTop.mpr
  intro b
  obtain ⟨n,hk,hb⟩ := ((eventually_gt_atTop k).and
    ((startIndex_tendsto k).eventually (eventually_ge_atTop b))).exists
  have hj := P_startIndex hk
  have h := cluster_index hk hj
  exact ⟨startIndex k n, hb, by omega⟩

theorem gap_liminf_real (k : ℕ) :
    liminf (fun j => (P (j+k) : ℝ) - P j) atTop ≤ (c k : ℝ) := by
  have hle (j : ℕ) := P_strictMono.monotone (Nat.le_add_right j k)
  refine liminf_le_of_frequently_le ?_ (isBoundedUnder_of_eventually_ge (a := 0) ?_)
  · apply (frequently_small_gaps k).mono
    intro j hj
    rw [← Nat.cast_sub (hle j)]
    exact Nat.cast_le.mpr hj
  · exact Eventually.of_forall fun j => sub_nonneg.mpr (Nat.cast_le.mpr (hle j))

/-- Use the complete lattice ℕ∞ so a divergent liminf would be +∞. -/
theorem gap_liminf (k : ℕ) :
    liminf (fun j => ((P (j+k) - P j : ℕ) : ℕ∞)) atTop ≤ (c k : ℕ∞) ∧
    (c k : ℕ∞) < ⊤ := by
  refine ⟨liminf_le_of_frequently_le' ?_,ENat.natCast_lt_top _⟩
  exact (frequently_small_gaps k).mono fun _ h => ENat.natCast_le_natCast.mpr h

theorem main :
    (∀ r : ℕ, 1 ≤ r → {x : ℕ | r ≤ intervalCount x (c (r-1))}.Infinite) ∧
    (∀ k : ℕ, 1 ≤ k →
      liminf (fun j => ((P (j+k) - P j : ℕ) : ℕ∞)) atTop ≤ (c k : ℕ∞) ∧
      (c k : ℕ∞) < ⊤) :=
  ⟨fun _ hr => intervals hr,fun k _ => gap_liminf k⟩

end Practical
