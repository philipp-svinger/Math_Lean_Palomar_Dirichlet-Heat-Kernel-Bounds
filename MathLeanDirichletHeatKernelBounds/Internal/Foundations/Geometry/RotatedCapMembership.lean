/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainClosing

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open MathLeanDirichletHeatKernelBounds.Internal Set Metric
open scoped NNReal

/-- The same public hypotheses supply the full analytic cap input in an
orthogonal chart: small slope, C¹ regularity, scale-correct Hölder modulus,
and exact membership from one selected witness. -/
theorem compact_patch_orthogonal_cap_input
    {d : ℕ} {α : ℝ} {Ω K : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hK : IsCompact K) (hKfront : K ⊆ frontier Ω) :
    ∃ a : CompactBoundaryAtlas α Ω K, ∃ R₀ > 0,
      ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
        ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
          x = z.val + tangentNormalMap (a.data z).chart.normal
            (y₀, (a.data z).chart.graph y₀) ∧
          let f : TangentPlane (a.data z).chart.normal → ℝ := fun u =>
            R⁻¹ * ((a.data z).chart.graph (y₀ + R • u) -
              (a.data z).chart.graph y₀)
          LipschitzOnWith (1 / 32) f (Metric.ball 0 4) ∧
            ContDiffOn ℝ 1 f (Metric.ball 0 4) ∧ f 0 = 0 ∧
            (∀ u ∈ Metric.ball (0 : TangentPlane (a.data z).chart.normal) 4,
              ∀ v ∈ Metric.ball (0 : TangentPlane (a.data z).chart.normal) 4,
                ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤
                  (a.holder : ℝ) * R ^ α * dist u v ^ α) ∧
            ∀ (u : TangentPlane (a.data z).chart.normal) (r : ℝ),
              x + R • tangentNormalMap (a.data z).chart.normal (u, r) ∈
                Metric.ball x a.radius →
              (x + R • tangentNormalMap (a.data z).chart.normal (u, r) ∈ Ω ↔
                f u < r) := by
  obtain ⟨a, ha, _⟩ := compactBoundary_uniformSmallSlopeCharts
    hΩ hα hK hKfront (1 / 32) (by norm_num)
  exact ⟨a, a.exists_uniform_recentered_graph_lipschitz hΩ hα hKfront ha⟩

/-- The normalized rotated graph uses the actual domain membership test on
the entire four-ball, with a cutoff uniform over the compact target patch. -/
theorem compact_patch_rotated_membership
    {d : ℕ} {α : ℝ} {Ω K : Set (Space (d + 1))}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hK : IsCompact K) (hKfront : K ⊆ frontier Ω) :
    ∃ a : CompactBoundaryAtlas α Ω K, ∃ R₀ > 0,
      ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
        ∃ z ∈ a.centers, ∃ y₀ : TangentPlane (a.data z).chart.normal,
          x = z.val + tangentNormalMap (a.data z).chart.normal
            (y₀, (a.data z).chart.graph y₀) ∧
          let c := (a.data z).chart
          let O := closingNormalRotation c.normal
          let P : Space (d + 1) →L[ℝ] TangentPlane c.normal :=
            (WithLp.fstL 2 ℝ (TangentPlane c.normal) ℝ).comp
              (((tangentNormalIsometry c.normal c.normal_unit).symm :
                Space (d + 1) →L[ℝ] WithLp 2 (TangentPlane c.normal × ℝ)).comp
                (O.symm : Space (d + 1) →L[ℝ] Space (d + 1)))
          ∀ q ∈ ball (0 : Space (d + 1)) 4,
            (x + R • O.symm q ∈ Ω ↔
              R⁻¹ * (c.graph (y₀ + R • P q) - c.graph y₀) < q 0) := by
  obtain ⟨a, R₁, hR₁, hscale⟩ :=
    compact_patch_orthogonal_cap_input hΩ hα hK hKfront
  refine ⟨a, min R₁ (a.radius / 8), lt_min hR₁ (div_pos a.radius_pos (by norm_num)), ?_⟩
  intro x hx R hR hRsmall
  obtain ⟨z, hz, y₀, hcoord, _, _, _, _, hmem⟩ :=
    hscale x hx R hR (hRsmall.trans (min_le_left _ _))
  have h4R : 4 * R ≤ a.radius := by
    have hle := hRsmall.trans (min_le_right _ _)
    linarith [a.radius_pos]
  let c := (a.data z).chart
  let f : TangentPlane c.normal → ℝ := fun u =>
    R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀)
  have hside := closing_orthogonal_recentered_mem_iff c.normal
    c.normal_unit x Ω R a.radius hR h4R f hmem
  refine ⟨z, hz, y₀, hcoord, ?_⟩
  simpa only [f, c] using hside

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing
