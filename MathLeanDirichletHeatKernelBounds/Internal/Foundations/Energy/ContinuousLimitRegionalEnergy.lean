/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyFatou
import Mathlib.Analysis.Normed.Group.Bounded

/-! Regional Sobolev membership of a continuous limit from eventual energy
budgets. The conclusion concerns the stated ball only. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- A continuous AE pointwise limit inherits an eventual regional energy
budget. Its local L² membership follows from continuity on the compact closed
ball, without a global L² or a boundary-reaching interaction assumption. -/
theorem memLocalEnergy_ball_of_continuous_limit_of_eventual_energy_bound
    {d : ℕ} (s : ℝ) (x₀ : Space d) (R : ℝ)
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hv : Continuous v)
    (hconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (B : ℝ≥0∞) (hB : B < ⊤)
    (henergy : ∀ᶠ n : ℕ in atTop,
      fractionalEnergy s (ball x₀ R) (ball x₀ R) (u n) ≤ B) :
    MemLocalEnergy s (ball x₀ R) (ball x₀ R) v ∧
      fractionalEnergy s (ball x₀ R) (ball x₀ R) v ≤ B := by
  have hliminf : liminf
      (fun n => fractionalEnergy s (ball x₀ R) (ball x₀ R) (u n)) atTop ≤ B := by
    refine liminf_le_of_le (by isBoundedDefault) ?_
    intro b hb
    obtain ⟨n, hn⟩ := (hb.and henergy).exists
    exact hn.1.trans hn.2
  have hbound := (fractionalEnergy_liminf_le_of_ae_restrict
    s (ball x₀ R) (ball x₀ R) u v hu hconv).trans hliminf
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x₀ R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : (volume : Measure (Space d)) (ball x₀ R) < ⊤)⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hv.continuousOn
  have hL2 : MemLp v 2 ((volume : Measure (Space d)).restrict (ball x₀ R)) := by
    apply MemLp.of_bound hv.aemeasurable.aestronglyMeasurable.restrict C
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hC x (ball_subset_closedBall hx)
  exact ⟨⟨hv.aemeasurable.restrict, hL2, hbound.trans_lt hB⟩, hbound⟩

end MathLeanDirichletHeatKernelBounds.Internal
