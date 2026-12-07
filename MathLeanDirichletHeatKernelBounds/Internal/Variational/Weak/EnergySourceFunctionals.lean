/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.L2DualPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedWeakLimit
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Actual L²-dual and L¹-pivot functionals on the compatible energy space. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {V H K : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- An actual L² dual datum acts on the first energy component. -/
def energyDualFunctional (Q : V →L[ℝ] H) (I : Set ℝ)
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)) :
    EnergyIntersection Q I →L[ℝ] ℝ :=
  (dualPairFunctional G).comp
    ((ContinuousLinearMap.fst ℝ (Lp V 2 (volume.restrict I))
      (Lp H ∞ (volume.restrict I))).comp (energyIntersection Q I).subtypeL)

theorem energyDualFunctional_apply (Q : V →L[ℝ] H) (I : Set ℝ)
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)) (U : EnergyIntersection Q I) :
    energyDualFunctional Q I G U = ∫ t in I, G t (U.val.1 t) :=
  dualPairFunctional_apply G U.val.1

/-- An actual integrable pivot datum acts after a fixed bounded spatial map.
The construction uses the L¹–L∞ pairing and the second energy component. -/
def energyL1Functional (Q : V →L[ℝ] H) (I : Set ℝ) (R : H →L[ℝ] K)
    (k : ℝ → K) (hk : Integrable k (volume.restrict I)) :
    EnergyIntersection Q I →L[ℝ] ℝ :=
  ((innerSL ℝ).lpPairing (volume.restrict I) 1 ∞
    ((memLp_one_iff_integrable.2 hk).toLp k)).comp
      ((R.compLpL ∞ (volume.restrict I)).comp
        ((ContinuousLinearMap.snd ℝ (Lp V 2 (volume.restrict I))
          (Lp H ∞ (volume.restrict I))).comp (energyIntersection Q I).subtypeL))

/-- The pivot functional is the literal integral of the supplied L¹ datum. -/
theorem energyL1Functional_apply (Q : V →L[ℝ] H) (I : Set ℝ) (R : H →L[ℝ] K)
    (k : ℝ → K) (hk : Integrable k (volume.restrict I))
    (U : EnergyIntersection Q I) :
    energyL1Functional Q I R k hk U =
      ∫ t in I, inner ℝ (k t) (R (U.val.2 t)) := by
  change (innerSL ℝ).lpPairing (volume.restrict I) 1 ∞
    ((memLp_one_iff_integrable.2 hk).toLp k) (R.compLp U.val.2) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.2 hk),
    R.coeFn_compLp U.val.2] with t hk' hR
  rw [hk', hR]
  rfl

theorem energyDualFunctional_smoothTensor (Q : V →L[ℝ] H) (I : Set ℝ)
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) (v : V) :
    energyDualFunctional Q I G (EnergyIntersection.smoothTensor Q I η hη hc v) =
      ∫ t in I, η t * G t v := by
  rw [energyDualFunctional_apply]
  apply integral_congr_ae
  filter_upwards [EnergyIntersection.smoothTensor_fst_ae Q I η hη hc v] with t ht
  simp only [ht, map_smul, smul_eq_mul]

theorem energyL1Functional_smoothTensor (Q : V →L[ℝ] H) (I : Set ℝ)
    (R : H →L[ℝ] K) (k : ℝ → K) (hk : Integrable k (volume.restrict I))
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) (v : V) :
    energyL1Functional Q I R k hk (EnergyIntersection.smoothTensor Q I η hη hc v) =
      ∫ t in I, η t * inner ℝ (k t) (R (Q v)) := by
  rw [energyL1Functional_apply]
  apply integral_congr_ae
  filter_upwards [(EnergyIntersection.smoothTensor Q I η hη hc v).property,
    EnergyIntersection.smoothTensor_fst_ae Q I η hη hc v] with t ht hv
  rw [← ht, hv, map_smul, map_smul, inner_smul_right]

theorem energyDualFunctional_timeIndicator (Q : V →L[ℝ] H) (I : Set ℝ)
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)) (U : EnergyIntersection Q I)
    (S : Set ℝ) (hS : MeasurableSet S) (hSI : S ⊆ I) :
    energyDualFunctional Q I G (EnergyIntersection.timeIndicator U S hS) =
      ∫ t in S, G t (U.val.1 t) := by
  rw [energyDualFunctional_apply]
  calc
    _ = ∫ t in I, S.indicator (fun t => G t (U.val.1 t)) t := by
      apply integral_congr_ae
      filter_upwards [EnergyIntersection.timeIndicator_fst_ae U S hS] with t ht
      rw [ht]
      by_cases hs : t ∈ S <;> simp [hs]
    _ = ∫ t in S, G t (U.val.1 t) := by
      rw [integral_indicator hS, Measure.restrict_restrict_of_subset hSI]

theorem energyL1Functional_timeIndicator (Q : V →L[ℝ] H) (I : Set ℝ)
    (R : H →L[ℝ] K) (k : ℝ → K) (hk : Integrable k (volume.restrict I))
    (U : EnergyIntersection Q I) (S : Set ℝ) (hS : MeasurableSet S) (hSI : S ⊆ I) :
    energyL1Functional Q I R k hk (EnergyIntersection.timeIndicator U S hS) =
      ∫ t in S, inner ℝ (k t) (R (U.val.2 t)) := by
  rw [energyL1Functional_apply]
  calc
    _ = ∫ t in I, S.indicator (fun t => inner ℝ (k t) (R (U.val.2 t))) t := by
      apply integral_congr_ae
      filter_upwards [EnergyIntersection.timeIndicator_snd_ae U S hS] with t ht
      rw [ht]
      by_cases hs : t ∈ S <;> simp [hs]
    _ = ∫ t in S, inner ℝ (k t) (R (U.val.2 t)) := by
      rw [integral_indicator hS, Measure.restrict_restrict_of_subset hSI]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
