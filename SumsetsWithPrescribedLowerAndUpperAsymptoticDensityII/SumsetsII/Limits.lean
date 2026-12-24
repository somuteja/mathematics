module
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

open Filter Topology

/-- A vanishing error preserves both extremal limits. -/
public theorem SumsetsII.limits_add_zero {u e : ℕ → ℝ}
    (hl : IsBoundedUnder (· ≥ ·) atTop u) (hu : IsBoundedUnder (· ≤ ·) atTop u)
    (he : Tendsto e atTop (𝓝 0)) :
    liminf (u + e) atTop = liminf u atTop ∧ limsup (u + e) atTop = limsup u atTop := by
  have el := he.isBoundedUnder_ge
  have eu := he.isBoundedUnder_le
  constructor
  · apply le_antisymm
    · simpa only [add_comm e u,he.limsup_eq,zero_add] using
        liminf_add_le el eu hl hu.isCoboundedUnder_ge
    · simpa only [he.liminf_eq,add_zero] using le_liminf_add hl hu el eu.isCoboundedUnder_ge
  · apply le_antisymm
    · simpa only [he.limsup_eq,add_zero] using limsup_add_le hl hu el.isCoboundedUnder_le eu
    · simpa only [he.liminf_eq,add_zero] using le_limsup_add hu hl.isCoboundedUnder_le eu el

