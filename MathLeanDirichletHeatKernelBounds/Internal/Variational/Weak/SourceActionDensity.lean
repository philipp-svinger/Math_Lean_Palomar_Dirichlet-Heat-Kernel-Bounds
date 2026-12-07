/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedSourceAction
import Mathlib.MeasureTheory.Integral.Prod

/-! Scalar time densities of represented physical source actions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set

/-- A represented source action has its actual spatial integral as an
integrable time density, including after every measurable time restriction. -/
theorem parabolicEnergy_sourceAction_timeDensity
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (F : ParabolicEnergy d s D I →L[ℝ] ℝ) (f : SpaceTime d → ℝ)
    (hF : ∀ (W : ParabolicEnergy d s D I) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W φ →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      F W = ∫ z in I ×ˢ D, f z * φ z)
    (U : ParabolicEnergy d s D I) (φ : SpaceTime d → ℝ)
    (hU : ParabolicEnergy.Represents U φ) :
    Integrable (fun t => ∫ x in D, f (t, x) * φ (t, x)) (volume.restrict I) ∧
      ∀ (S : Set ℝ) (hS : MeasurableSet S), S ⊆ I →
        F (EnergyIntersection.timeIndicator U S hS) =
          ∫ t in S, ∫ x in D, f (t, x) * φ (t, x) := by
  have hp : Integrable (fun z => f z * φ z)
      ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod I D]
    exact (hF U φ hU).1
  refine ⟨hp.integral_prod_left, ?_⟩
  intro S hS hSI
  have hlocal := parabolicEnergy_sourceAction_timeIndicator F f hF U φ hU hS hSI
  have hpS : Integrable (fun z => f z * φ z)
      ((volume.restrict S).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod S D]
    exact hlocal.1
  calc
    _ = ∫ z in S ×ˢ D, f z * φ z := hlocal.2
    _ = ∫ z, f z * φ z ∂((volume.restrict S).prod (volume.restrict D)) := by
      rw [spacetime_restrict_eq_prod S D]
    _ = ∫ t in S, ∫ x in D, f (t, x) * φ (t, x) := integral_prod _ hpS

end MathLeanDirichletHeatKernelBounds.Internal.Variational
