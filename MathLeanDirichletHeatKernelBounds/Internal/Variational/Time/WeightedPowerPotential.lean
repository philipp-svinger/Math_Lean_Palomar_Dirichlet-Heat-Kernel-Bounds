/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedScalarPotentialL2
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ClippedPowerPotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual weighted power integrability and the clipped primitive identity.
This is the static potential calculation in KW2022I, `MSgen`, used after
nonnegativity of the canonical trace has been proved. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter
open scoped NNReal ENNReal

/-- The actual weighted power is integrable and equals the scalar potential
plus its retained constant term, on any finite measure. -/
theorem weighted_clipped_power_potential_identity
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (w : α → ℝ) (hw : Measurable w) (hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    {ε θ : ℝ} (hε : 0 < ε) (hθ : θ < 1) (hθ0 : θ ≠ 0)
    (u : Lp ℝ 2 μ) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) :
    Integrable (fun x => w x * (u x + ε) ^ θ) μ ∧
      (∫ x, w x * (u x + ε) ^ θ ∂μ) =
        θ * weightedScalarPotential (clippedPowerPotential ε θ) w u +
          ε ^ θ * (∫ x, w x ∂μ) := by
  let B : ℝ≥0 := Real.toNNReal (ε ^ (θ - 1))
  have hB : ∀ r, ‖clippedPowerGradient ε θ r‖ ≤ (B : ℝ) := by
    intro r
    have hr := clippedPowerGradient_nonneg_le (r := r) hε hθ
    rw [Real.norm_eq_abs, abs_of_nonneg hr.1,
      Real.coe_toNNReal _ (Real.rpow_pos_of_pos hε _).le]
    exact hr.2
  have hΦ : ∀ r, HasDerivAt (clippedPowerPotential ε θ)
      (clippedPowerGradient ε θ r) r := fun _ => hasDerivAt_clippedPowerPotential hε hθ
  have hP := weightedScalarPotential_integrable w hw hw01 hΦ
    (clippedPowerGradient_lipschitz hε hθ) hB u
  have hwI : Integrable w μ := by
    apply (integrable_const (1 : ℝ)).mono' hw.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw01 x).1]
      exact (hw01 x).2
  have hfirst := hP.const_mul θ
  have hsecond := hwI.const_mul (ε ^ θ)
  have heq : (fun x => w x * (u x + ε) ^ θ) =ᵐ[μ]
      (fun x => θ * (w x * clippedPowerPotential ε θ (u x)) + ε ^ θ * w x) := by
    filter_upwards [hu0] with x hx
    have hformula := clippedPowerPotential_eq_rpow_sub_div hε hθ hθ0 hx
    rw [add_comm (u x) ε, hformula]
    field_simp [hθ0]
    ring
  refine ⟨(hfirst.add hsecond).congr heq.symm, ?_⟩
  calc
    _ = ∫ x, θ * (w x * clippedPowerPotential ε θ (u x)) + ε ^ θ * w x ∂μ :=
      integral_congr_ae heq
    _ = _ := by
      rw [integral_add hfirst hsecond, integral_const_mul, integral_const_mul]
      rfl

end MathLeanDirichletHeatKernelBounds.Internal.Variational
