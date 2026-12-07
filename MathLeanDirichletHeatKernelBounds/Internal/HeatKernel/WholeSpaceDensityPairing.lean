/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletBallPairingComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! Ball-indicator pairings of the actual whole-space operator and its density. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped InnerProductSpace

/-- Testing a whole-space L² vector against the indicator integrates it over the ball. -/
theorem wholeSpace_inner_ballIndicator_eq_integral
    {d : ℕ} (v : Lp ℝ 2 (volume : Measure (Space d))) (x : Space d) (r : ℝ) :
    ⟪v, wholeSpaceBallIndicator x r⟫_ℝ = ∫ z in ball x r, v z := by
  rw [l2_inner_eq_integral_mul, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [wholeSpaceBallIndicator_ae_eq x r] with z hz
  rw [hz]
  by_cases h : z ∈ ball x r <;> simp [h]

/-- Integrating against the L² ball datum cuts an ambient integral down to the ball. -/
theorem integral_mul_wholeSpaceBallIndicator
    {d : ℕ} (v : Space d → ℝ) (y : Space d) (r : ℝ) :
    (∫ w, v w * wholeSpaceBallIndicator y r w) = ∫ w in ball y r, v w := by
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [wholeSpaceBallIndicator_ae_eq y r] with w hw
  rw [hw]
  by_cases h : w ∈ ball y r <;> simp [h]

/-- A density representing the evolution on L² gives its two-ball pairing
with independent input and output radii. -/
theorem wholeSpace_density_ball_pairing
    {d : ℕ} {U : Lp ℝ 2 (volume : Measure (Space d)) → Lp ℝ 2 (volume : Measure (Space d))}
    {p : Space d × Space d → ℝ}
    (hrep : ∀ f : Lp ℝ 2 (volume : Measure (Space d)), ∀ᵐ z ∂volume,
      U f z = ∫ w, p (z, w) * f w) (x y : Space d) (r q : ℝ) :
    (∫ z in ball x r, ∫ w in ball y q, p (z, w)) =
      ⟪U (wholeSpaceBallIndicator y q), wholeSpaceBallIndicator x r⟫_ℝ := by
  rw [wholeSpace_inner_ballIndicator_eq_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (hrep (wholeSpaceBallIndicator y q))] with z hz
  rw [hz, integral_mul_wholeSpaceBallIndicator]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
