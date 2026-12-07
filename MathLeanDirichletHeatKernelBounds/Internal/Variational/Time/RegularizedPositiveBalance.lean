/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PivotPositiveMollification
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyMollificationTranspose

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A fixed-radius integrated balance for an internally compatible regularized
positive-part path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ContDiff Interval RealInnerProductSpace InnerProductSpace

/-- Integrate the actual positive-part derivative of a time-mollified interior
path, assuming only the corresponding positive part is compatible with the
energy space almost everywhere. This is fixed-regularization infrastructure;
it does not assert compatibility for an original physical path. -/
theorem regularizedPositivePart_timeMollify_balance
    {V E X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace X] (ν : Measure X)
    (T : HilbertTriple V (Lp ℝ 2 ν)) (Q : V →L[ℝ] E)
    (I : Set ℝ) (hI : MeasurableSet I)
    [IsFiniteMeasure (volume.restrict I)]
    (U : Lp (Lp ℝ 2 ν) 2 (volume.restrict I))
    (F : EnergyIntersection Q I →L[ℝ] ℝ)
    (heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → ∀ v : V,
      -(∫ τ in I, deriv η τ * T.pivot (U τ) v) =
        F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v))
    (ε : ℝ) (hε : 0 < ε)
    (P : EnergyIntersection Q I)
    (hP : ∀ᵐ τ ∂volume.restrict I,
      T.inclusion (P.val.1 τ) = positivePartL2
        (timeMollify ε hε (I.indicator (U : ℝ → Lp ℝ 2 ν)) τ))
    (r t : ℝ) (hrt : r ≤ t) (hIcc : Icc r t ⊆ I)
    (hradius : ∀ τ ∈ Icc r t, ∀ z : ℝ, ‖z‖ ≤ ε → τ - z ∈ I) :
    positivePartPotential
        (timeMollify ε hε (I.indicator (U : ℝ → Lp ℝ 2 ν)) t) -
      positivePartPotential
        (timeMollify ε hε (I.indicator (U : ℝ → Lp ℝ 2 ν)) r) =
      F (energyTimeMollifyCLM Q I hI ε hε
        (EnergyIntersection.timeIndicator P (Ioo r t) measurableSet_Ioo)) := by
  let : CompleteSpace (Lp ℝ 2 ν) := T.completeH
  let f : ℝ → Lp ℝ 2 ν := I.indicator (U : ℝ → Lp ℝ 2 ν)
  let avg : ℝ → Lp ℝ 2 ν := timeMollify ε hε f
  let avgDerivative : ℝ → Lp ℝ 2 ν := timeMollifyKernelDerivative ε hε f
  let potential : ℝ → ℝ := fun τ => positivePartPotential (avg τ)
  let potentialDerivative : ℝ → ℝ := fun τ =>
    ⟪positivePartL2 (avg τ), avgDerivative τ⟫_ℝ
  let reflectedSource : ℝ → ℝ := fun τ =>
    F (reflectedTensorOperator Q I ε hε τ (P.val.1 τ))
  have hf : MemLp f 2 volume := by
    dsimp only [f]
    exact (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp U)
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have havg : ContDiff ℝ ∞ avg := by
    dsimp only [avg]
    exact timeMollify_smooth ε hε f hloc
  have havgDeriv (τ : ℝ) : HasDerivAt avg (avgDerivative τ) τ := by
    dsimp only [avg, avgDerivative]
    exact timeMollify_hasDerivAt ε hε f hloc τ
  have havgDeriv_eq : (fun τ => deriv avg τ) = avgDerivative := by
    funext τ
    exact (havgDeriv τ).deriv
  have havgDerivative_continuous : Continuous avgDerivative := by
    rw [← havgDeriv_eq]
    exact havg.continuous_deriv (by norm_num)
  have hpositive_continuous : Continuous (fun τ => positivePartL2 (avg τ)) :=
    positivePartL2_continuous.comp havg.continuous
  have hpotentialDerivative_continuous : Continuous potentialDerivative := by
    change Continuous (fun τ =>
      ⟪positivePartL2 (avg τ), avgDerivative τ⟫_ℝ)
    exact continuous_inner.comp
      (hpositive_continuous.prodMk havgDerivative_continuous)
  have hpotential_continuous : Continuous potential := by
    change Continuous (fun τ => positivePartPotential (avg τ))
    exact contDiff_positivePartPotential.continuous.comp havg.continuous
  have hpotential_deriv (τ : ℝ) :
      HasDerivAt potential (potentialDerivative τ) τ := by
    dsimp only [potential, potentialDerivative]
    exact hasDerivAt_positivePartPotential (havgDeriv τ)
  have hFTC : (∫ τ in r..t, potentialDerivative τ) =
      potential t - potential r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrt
      hpotential_continuous.continuousOn
      (fun τ _ => hpotential_deriv τ)
      (hpotentialDerivative_continuous.intervalIntegrable r t)
  have hSI : Ioo r t ⊆ I := by
    rintro τ ⟨hrτ, hτt⟩
    exact hIcc ⟨hrτ.le, hτt.le⟩
  have hP_on : ∀ᵐ τ ∂volume.restrict (Ioo r t),
      T.inclusion (P.val.1 τ) = positivePartL2 (avg τ) := by
    have hP' := ae_restrict_of_ae_restrict_of_subset hSI hP
    simpa only [avg, f] using hP'
  have hsource_ae : potentialDerivative =ᵐ[volume.restrict (Ioo r t)]
      reflectedSource := by
    filter_upwards [hP_on, ae_restrict_mem measurableSet_Ioo] with τ hPτ hτ
    have hτcc : τ ∈ Icc r t := ⟨hτ.1.le, hτ.2.le⟩
    obtain ⟨hη, hc, hsupp, hpivot⟩ :=
      pivotTensor_positivePart_timeMollify_hasDerivAt ν T Q I hI U F heq
        ε hε τ (fun z hz => hradius τ hτcc z hz) (P.val.1 τ) hPτ
    have htensor : reflectedTensorOperator Q I ε hε τ (P.val.1 τ) =
        EnergyIntersection.smoothTensor Q I
          (fun x => timeMollifier ε hε (τ - x)) hη.continuous hc (P.val.1 τ) := by
      rw [reflectedTensorOperator_apply]
    have hvalues : F (EnergyIntersection.smoothTensor Q I
        (fun x => timeMollifier ε hε (τ - x)) hη.continuous hc (P.val.1 τ)) =
        potentialDerivative τ := by
      calc
        _ = deriv potential τ := hpivot.deriv.symm
        _ = potentialDerivative τ := (hpotential_deriv τ).deriv
    change potentialDerivative τ =
      F (reflectedTensorOperator Q I ε hε τ (P.val.1 τ))
    rw [← hvalues]
    exact congrArg F htensor.symm
  have hinterval : (∫ τ in r..t, potentialDerivative τ) =
      ∫ τ in Ioo r t, potentialDerivative τ := by
    rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  have hintegral : (∫ τ in Ioo r t, potentialDerivative τ) =
      ∫ τ in Ioo r t, reflectedSource τ := integral_congr_ae hsource_ae
  have htranspose := integral_energyFunctional_reflectedTensorOperator
    Q I hI ε hε P (Ioo r t) measurableSet_Ioo hSI F
  change potential t - potential r =
    F (energyTimeMollifyCLM Q I hI ε hε
      (EnergyIntersection.timeIndicator P (Ioo r t) measurableSet_Ioo))
  calc
    potential t - potential r = ∫ τ in r..t, potentialDerivative τ := hFTC.symm
    _ = ∫ τ in Ioo r t, potentialDerivative τ := hinterval
    _ = ∫ τ in Ioo r t, reflectedSource τ := hintegral
    _ = F (energyTimeMollifyCLM Q I hI ε hε
        (EnergyIntersection.timeIndicator P (Ioo r t) measurableSet_Ioo)) := htranspose.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
