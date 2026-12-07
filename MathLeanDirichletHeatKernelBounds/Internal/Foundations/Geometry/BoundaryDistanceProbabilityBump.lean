/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! A fixed smooth probability density for the regularized distance. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ContDiff

/-- Choose a nonnegative smooth probability density with compact support
strictly inside the unit ball. Its probability measure is concentrated
on vectors of norm at most one. -/
theorem exists_smooth_unit_ball_probability_density (d : ℕ) :
    ∃ φ : Space d → ℝ, ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z) ∧
      HasCompactSupport φ ∧ tsupport φ ⊆ ball (0 : Space d) 1 ∧
      let μ := (volume : Measure (Space d)).withDensity (fun z => ENNReal.ofReal (φ z))
      IsProbabilityMeasure μ ∧ ∀ᵐ z ∂μ, ‖z‖ ≤ 1 := by
  let b : ContDiffBump (0 : Space d) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : Space d → ℝ := b.normed volume
  let μ := (volume : Measure (Space d)).withDensity (fun z => ENNReal.ofReal (φ z))
  have hφ : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hNonneg (z : Space d) : 0 ≤ φ z := b.nonneg_normed (μ := volume) z
  have hSupp : tsupport φ ⊆ ball (0 : Space d) 1 := by
    rw [show tsupport φ = closedBall (0 : Space d) (1 / 2) from b.tsupport_normed_eq]
    exact closedBall_subset_ball (by norm_num)
  refine ⟨φ, hφ, hNonneg, b.hasCompactSupport_normed, hSupp, ⟨?_⟩, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (Eventually.of_forall hNonneg),
      b.integral_normed, ENNReal.ofReal_one]
  · have hMeas : Measurable (fun z => ENNReal.ofReal (φ z)) :=
      ENNReal.continuous_ofReal.measurable.comp hφ.continuous.measurable
    apply (ae_withDensity_iff hMeas).2
    filter_upwards [] with z
    intro hz
    have hz' : z ∈ Function.support φ := fun he => hz (by simp [he])
    exact (mem_ball_zero_iff.mp (hSupp (subset_tsupport _ hz'))).le

end MathLeanDirichletHeatKernelBounds.Internal
