/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergySourceFunctionals
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SourceActionDensity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EndpointBalanceExtension
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.InteriorL1Pairing

/-! Endpoint extension for an actual source balance, once its physical source
actions have supplied their full product-integrable densities. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped Interval InnerProductSpace

/-- Integrating a spatial source density over an ordered interval gives the
same integral as restricting the source to the corresponding spacetime box. -/
theorem intervalIntegral_sourceDensity_eq_spacetime
    {d : ℕ} {r t : ℝ} {I : Set ℝ} {D : Set (Space d)}
    (hrt : r ≤ t) (hSI : Ioo r t ⊆ I) (F : SpaceTime d → ℝ)
    (hF : Integrable F (volume.restrict (I ×ˢ D))) :
    (∫ τ in r..t, ∫ x in D, F (τ, x)) = ∫ z in Ioo r t ×ˢ D, F z := by
  rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo,
    spacetime_restrict_eq_prod (Ioo r t) D]
  apply (integral_prod _ _).symm
  rw [← spacetime_restrict_eq_prod (Ioo r t) D]
  exact hF.mono_measure (Measure.restrict_mono (prod_mono hSI (Subset.refl D)) le_rfl)

/-- Extend an interior balance with actual represented source actions to every
closed subinterval. The source hypotheses assert representation and
integrability for every energy representative; no derivative or endpoint
balance is assumed. -/
theorem parabolicEnergy_sourceEndpointBalance
    {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (a b : ℝ) (hab : a < b)
    (U : ParabolicEnergy d s D (Ioo a b))
    (φ : SpaceTime d → ℝ)
    (hU : ParabolicEnergy.Represents U φ)
    (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (F1 F2 : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
    (f1 f2 : SpaceTime d → ℝ)
    (hF1 : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (ψ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W ψ →
      Integrable (fun z => f1 z * ψ z)
          (volume.restrict (Ioo a b ×ˢ D)) ∧
        F1 W = ∫ z in Ioo a b ×ˢ D, f1 z * ψ z)
    (hF2 : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (ψ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W ψ →
      Integrable (fun z => f2 z * ψ z)
          (volume.restrict (Ioo a b ×ˢ D)) ∧
        F2 W = ∫ z in Ioo a b ×ˢ D, f2 z * ψ z)
    (E : ℝ → ℝ)
    (hE : ContinuousOn E (Icc a b))
    (hbal :
      let dualF : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ :=
        energyDualFunctional (parabolicEnergyInclusion d s D) (Ioo a b) G
      let pivotF : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ :=
        energyL1Functional (parabolicEnergyInclusion d s D) (Ioo a b)
          (LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D) k hk
      ∀ r t : ℝ, a < r → r ≤ t → t < b →
        E t - E r = (dualF + pivotF + F1 - F2)
          (EnergyIntersection.timeIndicator U (Ioo r t) measurableSet_Ioo)) :
    Integrable (fun τ => G τ (U.val.1 τ)) (volume.restrict (Ioo a b)) ∧
    Integrable (fun τ => inner ℝ (k τ)
      (HsZero.toL2Domain s D (U.val.1 τ))) (volume.restrict (Ioo a b)) ∧
    Integrable (fun z => f1 z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
    Integrable (fun z => f2 z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
    ∀ r t : ℝ, a ≤ r → r ≤ t → t ≤ b →
      E t - E r =
        (∫ τ in r..t, G τ (U.val.1 τ)) +
        (∫ τ in r..t, inner ℝ (k τ)
          (HsZero.toL2Domain s D (U.val.1 τ))) +
        (∫ z in Ioo r t ×ˢ D, f1 z * φ z) -
        (∫ z in Ioo r t ×ˢ D, f2 z * φ z) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  let Rdom : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (Space d)).restrict D) :=
    LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
  let dualF : ParabolicEnergy d s D I →L[ℝ] ℝ :=
    energyDualFunctional (parabolicEnergyInclusion d s D) I G
  let pivotF : ParabolicEnergy d s D I →L[ℝ] ℝ :=
    energyL1Functional (parabolicEnergyInclusion d s D) I Rdom k hk
  let dualDensity : ℝ → ℝ := fun τ => G τ (U.val.1 τ)
  let pivotDensity : ℝ → ℝ := fun τ =>
    inner ℝ (k τ) (HsZero.toL2Domain s D (U.val.1 τ))
  let pivotSecondDensity : ℝ → ℝ := fun τ =>
    inner ℝ (k τ) (Rdom (U.val.2 τ))
  let source1Density : ℝ → ℝ := fun τ => ∫ x in D, f1 (τ, x) * φ (τ, x)
  let source2Density : ℝ → ℝ := fun τ => ∫ x in D, f2 (τ, x) * φ (τ, x)
  let density : ℝ → ℝ := fun τ =>
    dualDensity τ + pivotDensity τ + source1Density τ - source2Density τ
  have hdual : Integrable dualDensity (volume.restrict I) := by
    exact dualPairFunctional_integrable G U.val.1
  have hpivotSecond : Integrable pivotSecondDensity (volume.restrict I) := by
    let kH : ℝ → Lp ℝ 2 (volume : Measure (Space d)) :=
      fun τ => ContinuousLinearMap.adjoint Rdom (k τ)
    have hkH : Integrable kH (volume.restrict I) :=
      (ContinuousLinearMap.adjoint Rdom).integrable_comp hk
    have hpair := energyIntersection_l1H_pairing_integrable
      (Q := parabolicEnergyInclusion d s D) kH hkH U
    apply hpair.congr
    filter_upwards [] with τ
    exact ContinuousLinearMap.adjoint_inner_left Rdom (U.val.2 τ) (k τ)
  have hcompat := parabolicEnergy_domain_ae_eq_restrictedSecond U
  have hpivotAE : pivotDensity =ᵐ[volume.restrict I] pivotSecondDensity := by
    filter_upwards [hcompat] with τ hτ
    exact congrArg (inner ℝ (k τ)) hτ
  have hpivot : Integrable pivotDensity (volume.restrict I) :=
    hpivotSecond.congr hpivotAE.symm
  have hsource1 := parabolicEnergy_sourceAction_timeDensity F1 f1 hF1 U φ hU
  have hsource2 := parabolicEnergy_sourceAction_timeDensity F2 f2 hF2 U φ hU
  have hdensity : Integrable density (volume.restrict I) := by
    exact ((hdual.add hpivot).add hsource1.1).sub hsource2.1
  have hpivotSet (S : Set ℝ) (hSI : S ⊆ I) :
      (∫ τ in S, pivotDensity τ) = ∫ τ in S, pivotSecondDensity τ := by
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hSI hpivotAE)
  have htotalInterior (r t : ℝ) (hr : a < r) (hrt : r ≤ t) (ht : t < b) :
      E t - E r = ∫ τ in r..t, density τ := by
    have hS : MeasurableSet (Ioo r t) := measurableSet_Ioo
    have hSI : Ioo r t ⊆ I := by
      intro τ hτ
      exact ⟨hr.trans hτ.1, hτ.2.trans ht⟩
    have hdualCut : dualF (EnergyIntersection.timeIndicator U (Ioo r t) hS) =
        ∫ τ in Ioo r t, dualDensity τ := energyDualFunctional_timeIndicator
      (parabolicEnergyInclusion d s D) I G U (Ioo r t) hS hSI
    have hpivotCut : pivotF (EnergyIntersection.timeIndicator U (Ioo r t) hS) =
        ∫ τ in Ioo r t, pivotDensity τ :=
      (energyL1Functional_timeIndicator
        (parabolicEnergyInclusion d s D) I Rdom k hk U (Ioo r t) hS hSI).trans
          (hpivotSet (Ioo r t) hSI).symm
    have hsource1Cut : F1 (EnergyIntersection.timeIndicator U (Ioo r t) hS) =
        ∫ τ in Ioo r t, source1Density τ := hsource1.2 (Ioo r t) hS hSI
    have hsource2Cut : F2 (EnergyIntersection.timeIndicator U (Ioo r t) hS) =
        ∫ τ in Ioo r t, source2Density τ := hsource2.2 (Ioo r t) hS hSI
    have hdualS : Integrable dualDensity (volume.restrict (Ioo r t)) :=
      hdual.mono_measure (Measure.restrict_mono hSI le_rfl)
    have hpivotS : Integrable pivotDensity (volume.restrict (Ioo r t)) :=
      hpivot.mono_measure (Measure.restrict_mono hSI le_rfl)
    have hsource1S : Integrable source1Density (volume.restrict (Ioo r t)) :=
      hsource1.1.mono_measure (Measure.restrict_mono hSI le_rfl)
    have hsource2S : Integrable source2Density (volume.restrict (Ioo r t)) :=
      hsource2.1.mono_measure (Measure.restrict_mono hSI le_rfl)
    have hsum1S : Integrable (fun τ => dualDensity τ + pivotDensity τ)
        (volume.restrict (Ioo r t)) := hdualS.add hpivotS
    have hsum2S : Integrable (fun τ => dualDensity τ + pivotDensity τ + source1Density τ)
        (volume.restrict (Ioo r t)) := hsum1S.add hsource1S
    calc
      E t - E r =
          dualF (EnergyIntersection.timeIndicator U (Ioo r t) hS) +
          pivotF (EnergyIntersection.timeIndicator U (Ioo r t) hS) +
          F1 (EnergyIntersection.timeIndicator U (Ioo r t) hS) -
          F2 (EnergyIntersection.timeIndicator U (Ioo r t) hS) := hbal r t hr hrt ht
      _ = (∫ τ in Ioo r t, dualDensity τ) +
            (∫ τ in Ioo r t, pivotDensity τ) +
            (∫ τ in Ioo r t, source1Density τ) -
            (∫ τ in Ioo r t, source2Density τ) := by
        exact congrArg₂ (fun x y : ℝ => x - y)
          (congrArg₂ (fun x y : ℝ => x + y)
            (congrArg₂ (fun x y : ℝ => x + y) hdualCut hpivotCut) hsource1Cut)
          hsource2Cut
      _ = ∫ τ in Ioo r t, density τ := by
        dsimp [density]
        rw [← integral_add hdualS hpivotS,
          ← integral_add hsum1S hsource1S,
          ← integral_sub hsum2S hsource2S]
      _ = ∫ τ in r..t, density τ := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hrt]
  have hclosed := interiorBalance_extend_closedInterval a b hab E density hE hdensity
    htotalInterior
  have hclosedBalance (r t : ℝ) (hr : a ≤ r) (hrt : r ≤ t) (ht : t ≤ b) :
      E t - E r = ∫ τ in r..t, density τ := hclosed r t hr hrt ht
  refine ⟨hdual, hpivot, (hF1 U φ hU).1, (hF2 U φ hU).1, ?_⟩
  intro r t hr hrt ht
  have hSI : Ioo r t ⊆ I := by
    intro τ hτ
    exact ⟨lt_of_le_of_lt hr hτ.1, lt_of_lt_of_le hτ.2 ht⟩
  have hdualS : Integrable dualDensity (volume.restrict (Ioo r t)) :=
    hdual.mono_measure (Measure.restrict_mono hSI le_rfl)
  have hpivotS : Integrable pivotDensity (volume.restrict (Ioo r t)) :=
    hpivot.mono_measure (Measure.restrict_mono hSI le_rfl)
  have hsource1S : Integrable source1Density (volume.restrict (Ioo r t)) :=
    hsource1.1.mono_measure (Measure.restrict_mono hSI le_rfl)
  have hsource2S : Integrable source2Density (volume.restrict (Ioo r t)) :=
    hsource2.1.mono_measure (Measure.restrict_mono hSI le_rfl)
  have hdualIt : IntervalIntegrable dualDensity volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2 hdualS
  have hpivotIt : IntervalIntegrable pivotDensity volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2 hpivotS
  have hsource1It : IntervalIntegrable source1Density volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2 hsource1S
  have hsource2It : IntervalIntegrable source2Density volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).2 hsource2S
  have hprod1 := intervalIntegral_sourceDensity_eq_spacetime hrt hSI
    (fun z => f1 z * φ z) (hF1 U φ hU).1
  have hprod2 := intervalIntegral_sourceDensity_eq_spacetime hrt hSI
    (fun z => f2 z * φ z) (hF2 U φ hU).1
  calc
    E t - E r = ∫ τ in r..t, density τ := hclosedBalance r t hr hrt ht
    _ = (∫ τ in r..t, dualDensity τ) +
          (∫ τ in r..t, pivotDensity τ) +
          (∫ τ in r..t, source1Density τ) -
          (∫ τ in r..t, source2Density τ) := by
      dsimp [density]
      rw [intervalIntegral.integral_sub ((hdualIt.add hpivotIt).add hsource1It)
            hsource2It,
        intervalIntegral.integral_add (hdualIt.add hpivotIt) hsource1It,
        intervalIntegral.integral_add hdualIt hpivotIt]
    _ = (∫ τ in r..t, G τ (U.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ)
            (HsZero.toL2Domain s D (U.val.1 τ))) +
          (∫ z in Ioo r t ×ˢ D, f1 z * φ z) -
          (∫ z in Ioo r t ×ˢ D, f2 z * φ z) := by
      exact congrArg₂ (fun x y : ℝ => x - y)
        (congrArg (fun x : ℝ => (∫ τ in r..t, dualDensity τ) +
          (∫ τ in r..t, pivotDensity τ) + x) hprod1) hprod2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
