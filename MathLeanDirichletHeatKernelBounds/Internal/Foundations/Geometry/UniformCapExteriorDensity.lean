/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.IntersectionDensity

/-! Exterior density on arbitrary ball caps of one fixed domain. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set MeasureTheory

/-- Fixed all-scale exterior density gives a single density constant for
every ball intersection. The frontier is covered by the physical boundary
and the boundary of the cutting ball. -/
theorem ball_intersection_exteriorMeasureDensityAllScales_of_exterior
    {d : ℕ} (hd : 0 < d) {D : Set (Space d)} {c : ℝ}
    (hD : ExteriorMeasureDensityAllScales D c) (x : Space d) {R : ℝ} (hR : 0 < R) :
    ExteriorMeasureDensityAllScales (D ∩ ball x R) (min c (1 / 4)) := by
  obtain ⟨hc, hρ⟩ := ball_exteriorMeasureDensityAllScales hd x R hR
  refine ⟨lt_min hD.1 hc, ?_⟩
  intro z hz r hr
  rcases frontier_inter_subset D (ball x R) hz with hzD | hzB
  · apply (measure_mono
      (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))).trans
    apply (hD.2 z hzD.1 r hr).trans
    exact measure_mono (fun _ hy => ⟨fun hm => hy.1 hm.1, hy.2⟩)
  · apply (measure_mono
      (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le))).trans
    apply (hρ z hzB.2 r hr).trans
    exact measure_mono (fun _ hy => ⟨fun hm => hy.1 hm.2, hy.2⟩)

end MathLeanDirichletHeatKernelBounds.Internal
