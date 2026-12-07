/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.TailDecomposition

open MeasureTheory Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- Finite annular Lᵖ averages and an Lᵖ far tail give a finite Lᵖ tail
on the same interval. The far tail is never replaced by an essential supremum. -/
theorem lp_far_tail (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hnear : ∀ j ∈ Finset.range N,
      tailShellAverageTimeNorm p I x₀ r θ j u < ∞)
    (hfar : tailTimeNorm p I s (θ ^ N * r) x₀ u < ∞) :
    tailTimeNorm p I s r x₀ u < ∞ := by
  have hbound := tailTimeNorm_le_geometric_annular_averages
    hd s hs p hp I x₀ hr hθ N u hu
  apply lt_of_le_of_lt hbound
  apply ENNReal.add_lt_top.mpr
  constructor
  · apply ENNReal.sum_lt_top.mpr
    intro j hj
    apply ENNReal.mul_lt_top
    · apply ENNReal.mul_lt_top
      · exact ENNReal.ofReal_lt_top
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
    · exact hnear j hj
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfar

/-- An intermediate-scale L∞ estimate must be supplied independently of the
Lᵖ far-tail input. It controls only the near annuli. -/
theorem separate_intermediate_Linfty (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (I : Set ℝ) (hI : (volume : Measure ℝ) I < ∞)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (u : SpaceTime d → ℝ) (hu : Measurable u)
    (M : ℕ → ℝ≥0∞)
    (hintermediate : ∀ j ∈ Finset.range N,
      tailShellAverageTimeNorm ∞ I x₀ r θ j u ≤ M j)
    (hM : ∀ j ∈ Finset.range N, M j < ∞)
    (hfar : tailTimeNorm p I s (θ ^ N * r) x₀ u < ∞) :
    tailTimeNorm p I s r x₀ u < ∞ := by
  have hbound := tailTimeNorm_le_of_intermediate_Linfty
    hd s hs p hp I hI x₀ hr hθ N u hu M hintermediate
  apply lt_of_le_of_lt hbound
  apply ENNReal.add_lt_top.mpr
  constructor
  · apply ENNReal.sum_lt_top.mpr
    intro j hj
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
    · exact ENNReal.mul_lt_top (hM j hj)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI.ne)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfar

/-- A nongeometric outer radius retains its residual annulus as a separate
Lᵖ norm, while the modified far tail keeps exponent `p`. -/
theorem modified_residual_lp (hd : 0 < d)
    (s σ : ℝ) (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    {r θ R : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (hR : θ ^ N * r ≤ R)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hnear : ∀ j ∈ Finset.range N,
      tailShellAverageTimeNorm p I x₀ r θ j u < ∞)
    (hresidual : modifiedTailResidualTimeNorm p I s σ B x₀ r θ R N u < ∞)
    (hfar : modifiedTailTimeNorm p I s σ B R x₀ u < ∞) :
    modifiedTailTimeNorm p I s σ B r x₀ u < ∞ := by
  have hbound := modifiedTailTimeNorm_le_geometric_annular_averages_residual
    hd s σ hs hσ hσs p hp I B hB x₀ hr hθ N hR u hu
  apply lt_of_le_of_lt hbound
  apply ENNReal.add_lt_top.mpr
  constructor
  · apply ENNReal.add_lt_top.mpr
    constructor
    · apply ENNReal.sum_lt_top.mpr
      intro j hj
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top))
        (hnear j hj)
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hresidual
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfar

end MathLeanDirichletHeatKernelBounds.Internal.TailDecomposition
