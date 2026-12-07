/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryDistanceFixedPoint
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistanceProbabilityBump
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryDistanceImplicit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryDistanceSmoothAverage
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Lieberman's averaging construction of a smooth regularized distance. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ContDiff

/-- A single density in dimension `d` gives the exact averaging fixed point
for every open domain with nonempty complement. -/
theorem exists_smooth_averaged_boundaryDistance_fixedPoint (d : ℕ) :
    ∃ φ : Space d → ℝ, ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z) ∧
      tsupport φ ⊆ ball (0 : Space d) 1 ∧
      let μ := (volume : Measure (Space d)).withDensity (fun z => ENNReal.ofReal (φ z))
      IsProbabilityMeasure μ ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
        ∃ δ : Space d → ℝ, LipschitzWith 2 δ ∧ ContDiffOn ℝ ∞ δ Ω ∧
          (∀ x, δ x = averagedBoundaryDistance Ω μ x (δ x)) ∧
          ∀ x, (2 / 3) * boundaryDistance Ω x ≤ δ x ∧ δ x ≤ 2 * boundaryDistance Ω x := by
  obtain ⟨φ, hφ, hφNonneg, _, hSupport, hProb, hConcentrated⟩ :=
    exists_smooth_unit_ball_probability_density d
  let μ := (volume : Measure (Space d)).withDensity (fun z => ENNReal.ofReal (φ z))
  have : IsProbabilityMeasure μ := hProb
  have hBall : Function.support φ ⊆ closedBall (0 : Space d) 1 :=
    (subset_tsupport φ).trans (hSupport.trans ball_subset_closedBall)
  refine ⟨φ, hφ, hφNonneg, hSupport, hProb, ?_⟩
  intro Ω hΩ hExterior
  obtain ⟨δ₀, hLip, hFixed, _, hDistance⟩ :=
    exists_averaged_boundaryDistance_fixedPoint Ω μ hConcentrated
  have hSmoothAverage := averagedBoundaryDistance_contDiffOn Ω φ hφ hφNonneg hBall
  have hSmooth := contDiffOn_of_averaged_boundaryDistance_fixedPoint hΩ hExterior μ
    hConcentrated δ₀ hLip hFixed (fun x => (hDistance x).1) hSmoothAverage
  exact ⟨δ₀, hLip, hSmooth, hFixed, hDistance⟩

/-- Every open set with nonempty complement admits a globally Lipschitz,
smooth interior regularized distance with the lower normalization
`boundaryDistance Ω ≤ δ`. -/
theorem exists_smooth_regularized_boundaryDistance
    {d : ℕ} (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hExterior : Ωᶜ.Nonempty) :
    ∃ δ : Space d → ℝ, LipschitzWith 3 δ ∧ ContDiffOn ℝ ∞ δ Ω ∧
      ∀ x, boundaryDistance Ω x ≤ δ x ∧ δ x ≤ 3 * boundaryDistance Ω x := by
  obtain ⟨_, _, _, _, _, hDomains⟩ := exists_smooth_averaged_boundaryDistance_fixedPoint d
  obtain ⟨δ₀, hLip, hSmooth, _, hDistance⟩ := hDomains Ω hΩ hExterior
  refine ⟨fun x => (3 / 2 : ℝ) * δ₀ x, LipschitzWith.of_dist_le_mul ?_,
    contDiffOn_const.mul hSmooth, ?_⟩
  · intro x y
    have h := hLip.dist_le_mul x y
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ))]
    rw [Real.dist_eq] at h
    change |δ₀ x - δ₀ y| ≤ 2 * dist x y at h
    change 3 / 2 * |δ₀ x - δ₀ y| ≤ 3 * dist x y
    linarith only [h]
  · intro x
    obtain ⟨hBelow, hAbove⟩ := hDistance x
    exact ⟨by linarith only [hBelow], by linarith only [hAbove]⟩

end MathLeanDirichletHeatKernelBounds.Internal
