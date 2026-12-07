/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The normalization factor in comparisons of ordinary tails at different radii. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set Metric
open scoped ENNReal

/-- Increasing the tail radius shrinks its integration domain, while the
normalizing factor contributes the explicit radius ratio. This holds even
when the tails are infinite. -/
theorem tail_le_scaled_tail_of_radius_le {d : ℕ}
    (s r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) (x₀ : Space d)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s R x₀ u t ≤ ENNReal.ofReal ((R / r) ^ (2 * s)) * tail s r x₀ u t := by
  have hR : 0 < R := hr.trans_le hrR
  have hcoeff : ENNReal.ofReal ((R / r) ^ (2 * s)) *
      ENNReal.ofReal (r ^ (2 * s)) = ENNReal.ofReal (R ^ (2 * s)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hR.le hr.le) _)]
    congr 1
    rw [Real.div_rpow hR.le hr.le]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne'
  unfold tail
  rw [← mul_assoc, hcoeff]
  exact mul_le_mul_of_nonneg_left (lintegral_mono_set
    (compl_subset_compl.mpr (ball_subset_ball hrR))) (by simp)

/-- The finite real-valued version retains the same normalization factor. -/
theorem tail_toReal_le_scaled_tail_of_radius_le {d : ℕ}
    (s r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) (x₀ : Space d)
    (u : SpaceTime d → ℝ) (t : ℝ) (htail : tail s r x₀ u t < ∞) :
    (tail s R x₀ u t).toReal ≤
      (R / r) ^ (2 * s) * (tail s r x₀ u t).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail).ne
    (tail_le_scaled_tail_of_radius_le s r R hr hrR x₀ u t)
  simpa only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (div_nonneg (hr.trans_le hrR).le hr.le) _)]
    using h

end MathLeanDirichletHeatKernelBounds.Internal
