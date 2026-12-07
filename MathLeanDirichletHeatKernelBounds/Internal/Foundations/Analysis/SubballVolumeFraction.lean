/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.Ring

/-! A contained ball gives a quantitative volume fraction without any
measurability assumption on the larger set. -/

@[expose] public section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set
open scoped ENNReal

/-- Outer-measure monotonicity and exact Euclidean ball scaling give the
relative volume occupied by a contained ball. The denominator is positive. -/
theorem subball_volume_fraction_lower_bound
    {d : ℕ} (hd : 0 < d) (o x : Space d) (S : Set (Space d))
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hball : ball x (ρ * r) ⊆ ball o r ∩ S) :
    ρ ^ d ≤ (volume : Measure (Space d)).real (ball o r ∩ S) /
      (volume : Measure (Space d)).real (ball o r) := by
  obtain ⟨hpos, hfinite⟩ := ball_volume_pos_finite o hr
  have hden : 0 < (volume : Measure (Space d)).real (ball o r) :=
    ENNReal.toReal_pos hpos.ne' hfinite.ne
  have hsetfinite : (volume : Measure (Space d)) (ball o r ∩ S) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt hfinite
  have hscale : (volume : Measure (Space d)).real (ball x (ρ * r)) =
      ρ ^ d * (volume : Measure (Space d)).real (ball o r) := by
    rw [ball_volume_real_eq_radius_pow hd x (mul_pos hρ hr),
      ball_volume_real_eq_radius_pow hd o hr, mul_pow]
    ring
  apply (le_div_iff₀ hden).2
  rw [← hscale]
  exact measureReal_mono hball hsetfinite.ne

end MathLeanDirichletHeatKernelBounds.Internal
