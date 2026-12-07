/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactBoundaryAtlas

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.CompactBoundaryAtlas

open Set Metric

variable {d : ℕ} {α : ℝ} {Ω : Set (Space d)}

/-- Fix the atlas before choosing a point in the boundary portion or a smaller
scale. Its chart has all three bounds and contains the moving-center ball. -/
theorem fixed_ball_atlas
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (p : Space d) (R : ℝ) :
    ∃ a : _root_.MathLeanDirichletHeatKernelBounds.Internal.CompactBoundaryAtlas
        α Ω (frontier Ω ∩ closedBall p R),
      0 < a.radius ∧
      ∀ x ∈ frontier Ω ∩ closedBall p R,
        ∀ r : ℝ, 0 < r → r ≤ a.radius →
          ∃ z ∈ a.centers,
            ball x r ⊆ ball z.val (a.data z).chart.radius ∧
            (a.data z).holder ≤ a.holder ∧
            (a.data z).lipschitz ≤ a.lipschitz ∧
            (a.data z).derivative ≤ a.derivative := by
  obtain ⟨a⟩ :=
    _root_.MathLeanDirichletHeatKernelBounds.Internal.compactBoundary_ball_uniformCharts
      hΩ hα p R
  refine ⟨a, a.radius_pos, ?_⟩
  intro x hx r _hr hr
  obtain ⟨z, hz, hpatch, hC, hL, hD⟩ := a.chart_on_moving_ball x hx
  exact ⟨z, hz, (ball_subset_ball hr).trans hpatch, hC, hL, hD⟩

/-- For a bounded domain, choose the chart bounds and a common positive
margin in `U` before selecting the center and scale. -/
theorem bounded_domain_margin
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hbounded : Bornology.IsBounded Ω)
    {U : Set (Space d)} (hU : IsOpen U) (hclosure : closure Ω ⊆ U) :
    ∃ a : _root_.MathLeanDirichletHeatKernelBounds.Internal.CompactBoundaryAtlas
        α Ω (frontier Ω), ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ x ∈ frontier Ω, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ z ∈ a.centers,
          ball x r ⊆ ball z.val (a.data z).chart.radius ∧
          ball x r ⊆ U ∧
          (a.data z).holder ≤ a.holder ∧
          (a.data z).lipschitz ≤ a.lipschitz ∧
          (a.data z).derivative ≤ a.derivative := by
  obtain ⟨a, ε, hε, hmargin⟩ :=
    _root_.MathLeanDirichletHeatKernelBounds.Internal.boundedDomain_uniformCharts_with_margin
      hΩ hα hbounded hU hclosure
  refine ⟨a, min a.radius ε, lt_min a.radius_pos hε, ?_⟩
  intro x hx r _hr hr
  obtain ⟨z, hz, hpatch, hC, hL, hD⟩ := a.chart_on_moving_ball x hx
  refine ⟨z, hz, ?_, ?_, hC, hL, hD⟩
  · exact (ball_subset_ball (hr.trans (min_le_left _ _))).trans hpatch
  · exact (ball_subset_ball (hr.trans (min_le_right _ _))).trans (hmargin x hx)

end MathLeanDirichletHeatKernelBounds.Internal.CompactBoundaryAtlas
