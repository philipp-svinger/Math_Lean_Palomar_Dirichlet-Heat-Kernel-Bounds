/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual physical and trace data for spatial constants on bounded domains.
No global `L²` or `Hˢ` membership is asserted. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal InnerProductSpace

/-- A spatially constant function has actual joint measurability, bounded-domain
space-time `L²`, zero full interaction energy, and finite integrated tail. -/
theorem boundedConstant_physicalData {d : ℕ} (hd : 0 < d) (s a b : ℝ)
    (hs : 0 < s) (D : Set (Space d)) (hDbounded : Bornology.IsBounded D)
    (c : ℝ) :
    AEStronglyMeasurable (fun _ : SpaceTime d => c)
        ((volume : Measure (SpaceTime d)).restrict
          (Ioo a b ×ˢ (univ : Set (Space d)))) ∧
    MemLp (fun _ : SpaceTime d => c) 2
        ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) ∧
    (∫⁻ _τ in Ioo a b,
      fractionalEnergy s D univ (fun _ : Space d => c)) = 0 ∧
    (∫⁻ _τ in Ioo a b,
      fractionalEnergy s D univ (fun _ : Space d => c)) < (∞ : ℝ≥0∞) ∧
    (∫⁻ _τ in Ioo a b,
      weightedTailNorm s (fun _ : Space d => c)) < (∞ : ℝ≥0∞) := by
  have hIfinite : (volume : Measure ℝ) (Ioo a b) < (∞ : ℝ≥0∞) := measure_Ioo_lt_top
  have hDfinite : (volume : Measure (Space d)) D < (∞ : ℝ≥0∞) := hDbounded.measure_lt_top
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr hIfinite.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDfinite.ne
  have hEnergyPoint (τ : ℝ) :
      fractionalEnergy s D univ (fun _ : Space d => c) = 0 := by
    calc
      fractionalEnergy s D univ (fun _ : Space d => c) =
          fractionalEnergy s D univ (fun x => c - c) :=
        (fractionalEnergy_sub_const_eq s c D univ (fun _ => c)).symm
      _ = 0 := by simp [fractionalEnergy]
  have hEnergyZero :
      (∫⁻ τ in Ioo a b,
        fractionalEnergy s D univ (fun _ : Space d => c)) = 0 := by
    calc
      (∫⁻ τ in Ioo a b,
          fractionalEnergy s D univ (fun _ : Space d => c)) =
          ∫⁻ τ in Ioo a b, (0 : ℝ≥0∞) := by
        apply lintegral_congr
        intro τ
        exact hEnergyPoint τ
      _ = 0 := by simp
  have hEnergyFinite :
      (∫⁻ τ in Ioo a b,
        fractionalEnergy s D univ (fun _ : Space d => c)) < (∞ : ℝ≥0∞) := by
    rw [hEnergyZero]
    exact ENNReal.zero_lt_top
  refine ⟨aestronglyMeasurable_const, ?_, hEnergyZero, hEnergyFinite, ?_⟩
  · rw [spacetime_restrict_eq_prod]
    exact memLp_const c
  · have htailPoint : weightedTailNorm s (fun _ : Space d => c) =
        ENNReal.ofReal |c| * weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
      simpa only [mul_one] using
        (weightedTailNorm_smul s c (fun _ : Space d => (1 : ℝ)))
    have htailPointFinite : weightedTailNorm s (fun _ : Space d => c) < (∞ : ℝ≥0∞) := by
      rw [htailPoint]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (weightedTailNorm_one_lt_top hd hs)
    calc
      (∫⁻ τ in Ioo a b, weightedTailNorm s (fun _ : Space d => c)) =
          ∫⁻ τ in Ioo a b,
            ENNReal.ofReal |c| * weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
        apply lintegral_congr
        intro τ
        exact htailPoint
      _ < (∞ : ℝ≥0∞) := by
        rw [← htailPoint, lintegral_const]
        exact ENNReal.mul_lt_top htailPointFinite
          (by simpa only [Measure.restrict_apply_univ] using hIfinite)

/-- The actual constant `L²(D)` trace is continuous on the closed interval and
represents the literal constant on `D` at every time. -/
theorem boundedConstant_trace {d : ℕ} (D : Set (Space d))
    (hDbounded : Bornology.IsBounded D) (c a b : ℝ) :
    ContinuousOn (fun _ : ℝ => boundedDomainConstantL2 D hDbounded c) (Icc a b) ∧
    ∀ _t : ℝ,
      (boundedDomainConstantL2 D hDbounded c : Space d → ℝ) =ᵐ[
        volume.restrict D] (fun _ => c) := by
  refine ⟨continuousOn_const, ?_⟩
  intro t
  exact boundedDomainConstantL2_ae D hDbounded c

/-- The literal constant has zero first-slot kernel energy form, for every
kernel and every test, without ellipticity, symmetry, or integrability bounds. -/
theorem energyForm_const_left_eq_zero {d : ℕ} (K : Kernel d) (t c : ℝ)
    (w : Space d → ℝ) :
    energyForm K t (fun _ : Space d => c) w = 0 := by
  simp [energyForm]

private theorem compactTimeDerivative_integral_zero {a b : ℝ} (hab : a < b)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηI : tsupport η ⊆ Ioo a b) :
    (∫ τ in Ioo a b, deriv η τ) = 0 := by
  have hηa : η a = 0 := by
    by_contra hne
    have ha : a ∈ tsupport η := subset_tsupport η (Function.mem_support.mpr hne)
    exact (lt_irrefl a) (hηI ha).1
  have hηb : η b = 0 := by
    by_contra hne
    have hb : b ∈ tsupport η := subset_tsupport η (Function.mem_support.mpr hne)
    exact (lt_irrefl b) (hηI hb).2
  have hηderiv : Continuous (deriv η) :=
    (contDiff_infty_iff_deriv.mp hη).2.continuous
  calc
    (∫ τ in Ioo a b, deriv η τ) = ∫ τ in Ioc a b, deriv η τ := by
      symm
      exact integral_Ioc_eq_integral_Ioo
    _ = ∫ τ in a..b, deriv η τ := by
      symm
      exact intervalIntegral.integral_of_le hab.le
    _ = η b - η a := by
      apply intervalIntegral.integral_deriv_eq_sub' η rfl
      · intro x hx
        exact (hη.differentiable (by simp)).differentiableAt
      · exact hηderiv.continuousOn
    _ = 0 := by simp [hηa, hηb]

/-- A literal spatial constant with its actual bounded-domain trace satisfies
the zero-source kernel tensor equation against every compact smooth time test.
The kernel is arbitrary; no global `L²` or `Hˢ` membership of the constant is
used. -/
theorem boundedConstant_tensorEquation {d : ℕ} (hd : 0 < d)
    (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (c : ℝ) (K : Kernel d) :
    ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot
            (boundedDomainConstantL2 D hDbounded c) w) +
        (∫ τ in Ioo a b, η τ * energyForm K τ
          (fun _ : Space d => c) (energyTestRep w)) = 0 := by
  intro η hη _hc hηI w
  have hderiv := compactTimeDerivative_integral_zero hab η hη hηI
  have hpivot :
      (∫ τ in Ioo a b, deriv η τ *
        (energyTriple hd s hs0 hs1 D hD).pivot
          (boundedDomainConstantL2 D hDbounded c) w) = 0 := by
    calc
      _ = (∫ τ in Ioo a b, deriv η τ) *
          (energyTriple hd s hs0 hs1 D hD).pivot
            (boundedDomainConstantL2 D hDbounded c) w := integral_mul_const _ _
      _ = 0 := by rw [hderiv]; simp
  have hform :
      (∫ τ in Ioo a b, η τ * energyForm K τ
        (fun _ : Space d => c) (energyTestRep w)) = 0 := by
    calc
      _ = ∫ τ in Ioo a b, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [] with τ
        rw [energyForm_const_left_eq_zero]
        ring
      _ = 0 := by simp
  rw [hpivot, hform]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational
