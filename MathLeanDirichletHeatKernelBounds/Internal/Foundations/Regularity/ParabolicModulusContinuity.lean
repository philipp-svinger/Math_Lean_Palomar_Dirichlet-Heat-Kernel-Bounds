/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Continuity of the actual representatives in a parabolic Hölder bound. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter Metric Set
open scoped Topology

/-- A joint space and time modulus with positive powers gives continuity on
the same set, including boundary points belonging to the set. -/
theorem continuousOn_of_parabolic_modulus
    {d : ℕ} {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Q : Set (SpaceTime d)} {v : SpaceTime d → ℝ}
    (h : ∀ z ∈ Q, ∀ w ∈ Q,
      |v z - v w| ≤ C * (‖z.2 - w.2‖ ^ a + |z.1 - w.1| ^ b)) :
    ContinuousOn v Q := by
  intro w hw
  let ω (z : SpaceTime d) := C * (‖z.2 - w.2‖ ^ a + |z.1 - w.1| ^ b)
  have hs : Continuous (fun z : SpaceTime d => ‖z.2 - w.2‖ ^ a) :=
    (Real.continuous_rpow_const ha.le).comp (continuous_snd.sub continuous_const).norm
  have ht : Continuous (fun z : SpaceTime d => |z.1 - w.1| ^ b) :=
    (Real.continuous_rpow_const hb.le).comp (continuous_fst.sub continuous_const).abs
  have hω : Continuous ω := continuous_const.mul (hs.add ht)
  have hωw : ω w = 0 := by simp [ω, Real.zero_rpow ha.ne', Real.zero_rpow hb.ne']
  have hωLim : Tendsto ω (𝓝[Q] w) (𝓝 0) :=
    hωw ▸ hω.continuousWithinAt
  have hMem : ∀ᶠ z in 𝓝[Q] w, z ∈ Q := self_mem_nhdsWithin
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hωLim
    (Eventually.of_forall fun _ => dist_nonneg)
    (hMem.mono fun z hz => by
      rw [Real.dist_eq]
      exact h z hz w hw)

end MathLeanDirichletHeatKernelBounds.Internal
