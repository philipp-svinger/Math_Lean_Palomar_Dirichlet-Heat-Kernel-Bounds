/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Extension

/-! Reflection of time on product measures restricted to space-time strips. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set

/-- Reflection of time preserves the restricted product measure for every
spatial set. This applies to the exterior condition and to energy pairings. -/
theorem terminalClock_prod_measurePreserving {X : Type*} [MeasureSpace X]
    [SFinite (volume : Measure X)] (c a b : ℝ) (S : Set X) :
    MeasurePreserving (fun z : ℝ × X => (c-z.1,z.2))
      (volume.restrict (Ioo (c-b) (c-a) ×ˢ S)) (volume.restrict (Ioo a b ×ˢ S)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  exact (Variational.energyTime_reflect_measurePreserving a b c).prod
      (MeasurePreserving.id ((volume : Measure X).restrict S))

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
