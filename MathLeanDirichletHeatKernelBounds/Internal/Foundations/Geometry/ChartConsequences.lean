/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainChartBounds

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainChartBounds

open Set Metric
open scoped NNReal

/-- The chart's graph point provides a concrete exterior comparison point. -/
theorem vertical_distance {d : ℕ}
    {Ω : Set (Space d)} {z : Space d}
    (c : Internal.LipschitzGraphChart Ω z)
    (y : Internal.TangentPlane c.normal) (hy : ‖y‖ < c.radius)
    (r : ℝ) (hr : |r| < c.radius)
    (hg : |c.graph y| < c.radius) (hinside : c.graph y < r) :
    boundaryDistance Ω (z + Internal.tangentNormalMap c.normal (y, r)) ≤
      r - c.graph y := by
  have h := c.boundaryDistance_le_verticalHeight y hy r hr hg
  simpa [abs_of_pos (sub_pos.mpr hinside)] using h

/-- On a buffered chart box the distance and the vertical height bound each
other with the chart's actual Lipschitz constant. -/
theorem buffered_vertical_distance_comparison {d : ℕ}
    {Ω : Set (Space d)} {z : Space d}
    (c : Internal.LipschitzGraphChart Ω z) (K : ℝ≥0)
    (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (y : Internal.TangentPlane c.normal) (hy : ‖y‖ < c.radius / 4)
    (r : ℝ) (hr : |r| < c.radius / 4)
    (hgap : 0 < r - c.graph y) (hgapSmall : r - c.graph y ≤ c.radius / 2) :
    (r - c.graph y) / (2 + (K : ℝ)) ≤
      boundaryDistance Ω (z + Internal.tangentNormalMap c.normal (y, r)) ∧
      boundaryDistance Ω (z + Internal.tangentNormalMap c.normal (y, r)) ≤
        r - c.graph y := by
  constructor
  · exact c.verticalHeight_le_boundaryDistance K hK y hy r hr hgap hgapSmall
  · have hybig : ‖y‖ < c.radius := by linarith
    have hrbig : |r| < c.radius := by linarith
    have hg : |c.graph y| < c.radius := by
      have htri : |c.graph y| ≤ |r| + |r - c.graph y| := by
        calc
          |c.graph y| = |r - (r - c.graph y)| := by congr 1; ring
          _ ≤ _ := by
            have h := abs_sub_le r 0 (r - c.graph y)
            simpa only [sub_zero, zero_sub, abs_neg,
              abs_sub_comm (c.graph y) r] using h
      rw [abs_of_pos hgap] at htri
      linarith
    exact vertical_distance c y hybig r hrbig hg (by linarith)

/-- The ambient defining-function Hölder estimate is used on the graph, then
the implicit derivative estimate is applied to two actual chart points. -/
theorem ambient_defining_function_holder {d : ℕ} {α : ℝ}
    {Ω : Set (Space d)} {z : Space d}
    (c : Internal.LipschitzGraphChart Ω z) (ρ : Space d → ℝ)
    (hρ : ∀ y ∈ ball (0 : Internal.TangentPlane c.normal) c.radius,
      DifferentiableAt ℝ ρ (z + Internal.tangentNormalMap c.normal (y, c.graph y)))
    (hroot : ∀ y ∈ ball (0 : Internal.TangentPlane c.normal) c.radius,
      ρ (z + Internal.tangentNormalMap c.normal (y, c.graph y)) = 0)
    (m : ℝ) (hm : 0 < m)
    (hNormal : ∀ y ∈ ball (0 : Internal.TangentPlane c.normal) c.radius,
      m ≤ |(fderiv ℝ ρ (z + Internal.tangentNormalMap c.normal (y, c.graph y))) c.normal|)
    (U : ℝ≥0) (hUpper : ∀ y ∈ ball (0 : Internal.TangentPlane c.normal) c.radius,
      ‖fderiv ℝ ρ (z + Internal.tangentNormalMap c.normal (y, c.graph y))‖ ≤ U)
    (K : ℝ≥0) (hK : LipschitzOnWith K c.graph (ball 0 c.radius))
    (T : Set (Space d))
    (hmap : ∀ y ∈ ball (0 : Internal.TangentPlane c.normal) c.radius,
      z + Internal.tangentNormalMap c.normal (y, c.graph y) ∈ T)
    (H : ℝ≥0) (hα : 0 < α)
    (hHolder : HolderOnWith H α.toNNReal (fderiv ℝ ρ) T)
    (y y' : Internal.TangentPlane c.normal)
    (hy : y ∈ ball 0 c.radius) (hy' : y' ∈ ball 0 c.radius) :
    ‖fderiv ℝ c.graph y - fderiv ℝ c.graph y'‖ ≤
      let H' : ℝ≥0 := H * (1 + K) ^ (α.toNNReal : ℝ)
      ((H' : ℝ) + (H' : ℝ) * ((U : ℝ) / m)) / m * dist y y' ^ α := by
  let H' : ℝ≥0 := H * (1 + K) ^ (α.toNNReal : ℝ)
  have hGraph := c.defining_derivative_holder_on_graph ρ K hK T hmap H hHolder
  exact c.graphChart_derivative_holder ρ hρ hroot m hm hNormal U hUpper H'
    hα.le hGraph y y' hy hy'

end MathLeanDirichletHeatKernelBounds.Internal.DomainChartBounds
