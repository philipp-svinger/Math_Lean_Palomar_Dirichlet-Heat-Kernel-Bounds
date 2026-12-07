/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Pairing
public import Mathlib.MeasureTheory.Function.Holder

/-! Continuous dual action of a temporal L² path of spatial functionals. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open scoped ENNReal

variable {α V : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Evaluation as a continuous bilinear map, ordered for `lpPairing`. -/
def dualPairEvaluation : (V →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ :=
  ContinuousLinearMap.flip
    (ContinuousLinearMap.apply ℝ ℝ :
      V →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)

/-- The full continuous dual action on temporal `L²(V)`, constructed by
specializing the continuous `Lᵖ` pairing to evaluation. -/
def dualPairFunctional (F : Lp (V →L[ℝ] ℝ) 2 μ) :
    Lp V 2 μ →L[ℝ] ℝ :=
  (dualPairEvaluation (V := V)).lpPairing μ 2 2 F

/-- Evaluation of the full temporal dual action is the integral of the
pointwise dual pairing. -/
theorem dualPairFunctional_apply (F : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ) :
    dualPairFunctional F u = ∫ t, F t (u t) ∂μ := by
  simp [dualPairFunctional, dualPairEvaluation, ContinuousLinearMap.lpPairing_eq_integral]

/-- The full temporal dual action is bounded by the L² norm of its
dual-valued datum. -/
theorem dualPairFunctional_norm_le (F : Lp (V →L[ℝ] ℝ) 2 μ) :
    ‖dualPairFunctional F‖ ≤ ‖F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro u
  rw [dualPairFunctional_apply]
  simpa only [Real.norm_eq_abs] using dualPair_integral_bound F u

/-- The zero L² dual datum induces the zero functional on the full temporal
`L²(V)` space. -/
@[simp] theorem dualPairFunctional_zero :
    dualPairFunctional (0 : Lp (V →L[ℝ] ℝ) 2 μ) = 0 := by
  simp [dualPairFunctional]

/-- The pointwise action in the full dual construction is integrable for every
temporal `L²` test. -/
theorem dualPairFunctional_integrable (F : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ) :
    Integrable (fun t => F t (u t)) μ :=
  dualPair_integrable F u

end MathLeanDirichletHeatKernelBounds.Internal.Variational
