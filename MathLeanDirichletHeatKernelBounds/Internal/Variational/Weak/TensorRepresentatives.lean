/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedWeakLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Actual representatives and source pairings for compact time tensors. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A continuous compactly supported time factor times an energy vector is
represented by the corresponding pointwise zero-exterior spacetime tensor. -/
theorem parabolicEnergy_smoothTensor_represents
    {d : ℕ} {s : ℝ} {D : Set (Space d)} (hD : MeasurableSet D) (I : Set ℝ)
    (v : HsZero d s D) (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) :
    ParabolicEnergy.Represents
      (EnergyIntersection.smoothTensor (V := HsZero d s D)
        (parabolicEnergyInclusion d s D) I η hη hc v)
      (fun z : SpaceTime d => η z.1 * energyTestRep v z.2) := by
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    parabolicEnergyInclusion d s D
  let W : EnergyIntersection Q I :=
    EnergyIntersection.smoothTensor Q I η hη hc v
  let φ : SpaceTime d → ℝ := fun z => η z.1 * energyTestRep v z.2
  have hspec := energyTestRep_spec hD v
  have hηmeas : AEStronglyMeasurable η (volume.restrict I) :=
    hη.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hφmeas : AEStronglyMeasurable φ (volume.restrict (I ×ˢ univ)) := by
    rw [spacetime_restrict_eq_prod I univ, Measure.restrict_univ]
    exact hηmeas.comp_fst.mul hspec.2.1.1.aestronglyMeasurable.comp_snd
  have hQv : (Q v : Space d → ℝ) =ᵐ[volume] energyTestRep v := by
    change (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume] energyTestRep v
    exact hspec.1.symm
  have hQsmul (t : ℝ) :
      (Q (η t • v) : Space d → ℝ) =ᵐ[volume]
        (fun x => η t * energyTestRep v x) := by
    calc
      (Q (η t • v) : Space d → ℝ) =ᵐ[volume]
          ((η t • Q v : Lp ℝ 2 (volume : Measure (Space d))) : Space d → ℝ) := by
        rw [map_smul]
      _ =ᵐ[volume] (fun x => η t * energyTestRep v x) := by
        filter_upwards [Lp.coeFn_smul (η t) (Q v), hQv] with x hsm hq
        simp only [hsm, Pi.smul_apply, hq, smul_eq_mul]
  change EnergyIntersection.Represents Q W φ
  refine ⟨hφmeas, ?_⟩
  filter_upwards [EnergyIntersection.smoothTensor_fst_ae Q I η hη hc v] with t ht
  change (Q ((EnergyIntersection.smoothTensor Q I η hη hc v).val.1 t) :
    Space d → ℝ) =ᵐ[volume] (fun x => η t * energyTestRep v x)
  have he := congrArg Q ht
  have he' := congrArg
    (fun z : Lp ℝ 2 (volume : Measure (Space d)) => (z : Space d → ℝ)) he
  exact (Filter.EventuallyEq.of_eq he').trans (hQsmul t)

/-- The source functional on a compact time tensor is the actual iterated
spacetime integral against the pointwise energy representative. -/
theorem parabolicEnergy_smoothTensor_source_eq
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ} (hD : MeasurableSet D)
    (F : ParabolicEnergy d s D I →L[ℝ] ℝ) (f : SpaceTime d → ℝ)
    (hF : ∀ (W : ParabolicEnergy d s D I) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W φ →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      F W = ∫ z in I ×ˢ D, f z * φ z)
    (v : HsZero d s D) (η : ℝ → ℝ) (hη : Continuous η)
    (hc : HasCompactSupport η) :
    F (EnergyIntersection.smoothTensor (V := HsZero d s D)
      (parabolicEnergyInclusion d s D) I η hη hc v) =
      ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep v x := by
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    parabolicEnergyInclusion d s D
  let W : ParabolicEnergy d s D I :=
    EnergyIntersection.smoothTensor Q I η hη hc v
  let φ : SpaceTime d → ℝ := fun z => η z.1 * energyTestRep v z.2
  have hrep := parabolicEnergy_smoothTensor_represents hD I v η hη hc
  have hsource := hF W φ hrep
  have hsourceProd : Integrable (fun z : SpaceTime d => f z * φ z)
      ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod I D]
    exact hsource.1
  calc
    _ = ∫ z in I ×ˢ D, f z * φ z := hsource.2
    _ = ∫ z : SpaceTime d, f z * φ z
          ∂((volume.restrict I).prod (volume.restrict D)) := by
      rw [spacetime_restrict_eq_prod I D]
    _ = ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) :=
      integral_prod _ hsourceProd
    _ = ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep v x := by
      apply integral_congr_ae
      filter_upwards [] with t
      calc
        (∫ x in D, f (t, x) * φ (t, x)) =
            ∫ x in D, η t * (f (t, x) * energyTestRep v x) := by
          apply integral_congr_ae
          filter_upwards [] with x
          dsimp [φ]
          ring
        _ = η t * ∫ x in D, f (t, x) * energyTestRep v x := by
          rw [integral_const_mul]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
