module

public import Polygonal.Stewart

@[expose] public section

namespace Practical
open Nat Finset

variable {m n p : ℕ}

lemma sigma_mono (hn : 0 < n) (hd : m ∣ n) : sigma m ≤ sigma n := by
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_divisors.mpr ⟨(dvd_of_mem_divisors hx).trans hd,hn.ne'⟩

/-- The multiplication property from the introduction, without coprimality. -/
theorem IsPractical.mul (h : IsPractical n) (hm : 0 < m) (hb : m ≤ sigma n + 1) :
    IsPractical (n*m) := by
  have hn := h.1
  have hnm := Nat.mul_pos hn hm
  apply (stewart_sierpinski hnm).mpr
  intro p hp hd
  apply le_trans (b := sigma (prior n p) + 1)
  · rcases le_or_gt p n with hl|hl
    · exact h.cut hl
    have hpm := (hp.dvd_mul.mp hd).resolve_left (fun d => hl.not_ge (le_of_dvd hn d))
    have hsub : n ∣ prior n p :=
      dvd_prior hn (dvd_refl _) fun q _ hq => (le_of_dvd hn hq).trans_lt hl
    exact (le_of_dvd hm hpm).trans (hb.trans (Nat.add_le_add_right (sigma_mono (prior_pos _ _) hsub) _))
  · exact Nat.add_le_add_right (sigma_mono (prior_pos _ _)
      (dvd_prior hnm ((prior_dvd hn p).trans (dvd_mul_right ..))
        (fun _ hq hdq => prior_lt_prime hq hdq))) _

lemma practical_one : IsPractical 1 :=
  (stewart_sierpinski (by decide : 0 < 1)).mpr fun _ hp hd => (hp.not_dvd_one hd).elim

lemma sigma_prime_mul (hn : 0 < n) (hp : p.Prime) (hc : ¬p ∣ n) :
    sigma (n*p) = sigma n * (p+1) := by
  have e := layer hn hp 0
  have hd := layer_disjoint hp hc 0
  simp only [zero_add, pow_zero, pow_one, mul_one] at e hd
  unfold sigma
  rw [e, layer_sum hp.pos hd (fun _ _ => rfl)]
  ring

end Practical
