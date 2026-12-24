import Sumsets.Periodic

noncomputable section
open Filter Topology Finset
open scoped Classical Pointwise
namespace Sumsets

def left (α : ℝ) (i : ℕ) := ⌈α^i⌉₊
def right (α β : ℝ) (i : ℕ) := ⌊β*α^i⌋₊ + 1

theorem endpoints {α β : ℝ} (hβ : 1 < β) (hα : β < α) (i : ℕ) :
    left α i ≤ right α β i ∧ right α β i ≤ left α (i+1) := by
  have hp : 0 < α := by linarith
  have hb : 0 < β := by linarith
  constructor
  · apply Nat.ceil_le.mpr
    unfold right
    rw [Nat.cast_succ]
    exact (le_mul_of_one_le_left (by positivity) hβ.le).trans (Nat.lt_floor_add_one _).le
  · have h := (Nat.floor_le (show 0 ≤ β*α^i by positivity)).trans_lt
      (mul_lt_mul_of_pos_right hα (pow_pos hp i))
    rw [mul_comm α, ← pow_succ] at h
    exact Nat.lt_ceil.mpr h

theorem linear_error {α : ℝ} (ha : 1 < α) {L : ℕ → ℕ} {S : Set ℕ} {a K F : ℝ}
    (hL : ∀ i, α^i ≤ (L i : ℝ))
    (h : ∀ᶠ i in atTop, |C S (L i) - a * L i| ≤ F + i*K) :
    Tendsto (fun i => D S (L i)) atTop (𝓝 a) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt ha
  have h1 : Tendsto (fun i : ℕ => F/α^i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have h2 : Tendsto (fun i : ℕ => (i:ℝ)/α^i*K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 ha).mul_const K
  apply approx (tendsto_const_nhds (x:=a)) (by simpa only [add_zero] using h1.add h2)
  filter_upwards [h] with i hi
  have hp : 0 < α^i := pow_pos (by linarith) _
  have hl := hp.trans_le (hL i)
  rw [D,div_sub' hl.ne',mul_comm (L i : ℝ) a,abs_div,abs_of_pos hl]
  calc
    _ ≤ (F+i*K)/α^i := (div_le_div_of_nonneg_right hi hl.le).trans (div_le_div_of_nonneg_left ((abs_nonneg _).trans hi) hp (hL i))
    _ = _ := by ring

/-- The discrepancy from the geometric sum grows by a bounded amount per block. -/
theorem geometric {α β a b d E : ℝ} {S : Set ℕ} (hβ : 1 < β) (hα : β < α)
    (f : Flow S (left α) (right α β) d E)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ d)
    (e : a * α = b * β) (e' : a + d*(β-1) = b*β) : Pair S a b := by
  have hα' := hβ.trans hα
  have hp : 0 < α := by linarith
  have hbp : 0 < β := by linarith
  let L := left α
  let R := right α β
  have l (i : ℕ) : α^i ≤ (L i : ℝ) ∧ (L i : ℝ) ≤ α^i+1 :=
    ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le⟩
  have r (i : ℕ) : β*α^i ≤ (R i : ℝ) ∧ (R i : ℝ) ≤ β*α^i+1 := by
    unfold R right
    rw [Nat.cast_succ]
    exact ⟨(Nat.lt_floor_add_one _).le,by linarith [Nat.floor_le (show 0 ≤ β*α^i by positivity)]⟩
  let K := 2*E + 2*d
  have hd : 0 ≤ d := by linarith
  have hK : 0 ≤ K := by unfold K; linarith [f.err]
  obtain ⟨I,hI⟩ := eventually_atTop.mp f.blocks
  let F := |C S (L I) - a * α^I|
  have move (i : ℕ) (hi : I ≤ i) :
      |(C S (R i) - b * (β*α^i)) - (C S (L i) - a * α^i)| ≤ E + 2*d := by
    obtain ⟨hl,_,h,_⟩ := hI i hi
    obtain ⟨h1,h2⟩ := abs_le.mp (h _ hl le_rfl)
    change -E ≤ C S (R i) - C S (L i) - d * ((R i : ℝ) - L i) at h1
    change C S (R i) - C S (L i) - d * ((R i : ℝ) - L i) ≤ E at h2
    rw [abs_le]
    constructor <;> linarith only [h1,h2,hd,congrArg (· * α^i) e',
      mul_le_mul_of_nonneg_left (l i).1 hd,mul_le_mul_of_nonneg_left (l i).2 hd,
      mul_le_mul_of_nonneg_left (r i).1 hd,mul_le_mul_of_nonneg_left (r i).2 hd]
  have main (i : ℕ) (hi : I ≤ i) : |C S (L i) - a * α^i| ≤ F + i*K := by
    induction i, hi using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ i hi ih =>
      obtain ⟨_,hr,_,g⟩ := hI i hi
      have g' := (step S hr).1
      have eq : a * α^(i+1) = b * (β*α^i) := by rw [pow_succ',← mul_assoc,e,mul_assoc]
      rw [eq,Nat.cast_succ,abs_le]
      change C S (L (i+1)) - C S (R i) ≤ E at g
      change C S (R i) ≤ C S (L (i+1)) at g'
      obtain ⟨m1,m2⟩ := abs_le.mp (move i hi)
      unfold K at *
      constructor <;> linarith only [m1,m2,g,g',(abs_le.mp ih).1,(abs_le.mp ih).2,f.err]
  apply f.pair ha hab hb
  · apply linear_error hα' (K:=K) (F:=F+a) (fun i => (l i).1)
    filter_upwards [eventually_ge_atTop I] with i hi
    obtain ⟨m1,m2⟩ := abs_le.mp (main i hi)
    rw [abs_le]
    constructor <;> linarith only [m1,m2,ha,mul_le_mul_of_nonneg_left (l i).1 ha,
      mul_le_mul_of_nonneg_left (l i).2 ha]
  · apply linear_error hα' (K:=K) (F:=F+E+2*d+b)
      (fun i => (le_mul_of_one_le_left (by positivity) hβ.le).trans (r i).1)
    filter_upwards [eventually_ge_atTop I] with i hi
    obtain ⟨m1,m2⟩ := abs_le.mp (main i hi)
    obtain ⟨t1,t2⟩ := abs_le.mp (move i hi)
    have h := ha.trans hab
    rw [abs_le]
    constructor <;> linarith only [m1,m2,t1,t2,h,mul_le_mul_of_nonneg_left (r i).1 h,
      mul_le_mul_of_nonneg_left (r i).2 h]

end Sumsets
