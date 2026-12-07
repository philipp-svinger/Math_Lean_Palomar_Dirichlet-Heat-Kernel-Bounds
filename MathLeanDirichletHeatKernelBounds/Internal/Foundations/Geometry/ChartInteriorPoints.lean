/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainCharts

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainCharts

open Set Metric

/-- Apply the public-domain chart theorem at a genuine boundary point. The two
normal test points lie on opposite sides of the graph. -/
theorem oriented_graph_side {d : ℕ} {α : ℝ}
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (z : Space d) (hz : z ∈ frontier Ω) :
    ∃ c : Internal.LipschitzGraphChart Ω z,
      z + Internal.tangentNormalMap c.normal (0, c.radius / 2) ∈ Ω ∧
      z + Internal.tangentNormalMap c.normal (0, -(c.radius / 2)) ∉ Ω := by
  obtain ⟨c⟩ := Internal.IsC1AlphaDomain.exists_graphChart hΩ z hz
  have hzero : ‖(0 : Internal.TangentPlane c.normal)‖ < c.radius := by
    simpa using c.radius_pos
  have hhalf : |c.radius / 2| < c.radius := by
    rw [abs_of_pos (by linarith [c.radius_pos])]
    linarith [c.radius_pos]
  refine ⟨c, ?_, ?_⟩
  · exact (c.mem_iff 0 hzero (c.radius / 2) hhalf).2 (by
      rw [c.graph_zero]
      linarith [c.radius_pos])
  · intro houtside
    have hpositive := (c.mem_iff 0 hzero (-(c.radius / 2)) (by simpa using hhalf)).1 houtside
    rw [c.graph_zero] at hpositive
    linarith [c.radius_pos]

end MathLeanDirichletHeatKernelBounds.Internal.DomainCharts
