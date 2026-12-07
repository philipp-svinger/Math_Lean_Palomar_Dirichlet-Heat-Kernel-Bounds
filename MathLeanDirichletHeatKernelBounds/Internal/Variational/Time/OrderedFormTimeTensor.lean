/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedWeakLimit

/-! Temporal dual pairings for the smooth tests of the ordered form balances. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.EnergyIntersection

open MeasureTheory
open scoped ENNReal

/-- Pairing an L² dual datum against a smooth time tensor is integrable. -/
theorem integrable_smoothTensor_dualPair {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (η : ℝ → ℝ) (hη : Continuous η)
    (hc : HasCompactSupport η) (v : V) (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)) :
    Integrable (fun t => η t * F t v) (volume.restrict I) := by
  apply (dualPair_integrable F (smoothTensor Q I η hη hc v).val.1).congr
  filter_upwards [smoothTensor_fst_ae Q I η hη hc v] with t ht
  change F t _ = η t * F t v
  rw [ht, map_smul, smul_eq_mul]

end MathLeanDirichletHeatKernelBounds.Internal.Variational.EnergyIntersection

end
