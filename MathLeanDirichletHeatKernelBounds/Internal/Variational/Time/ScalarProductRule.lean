/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Support

/-! Finite-interval scalar integration by parts for smooth compactly supported tests. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- On a finite interval, the products of a smooth test and a `C¹` coefficient or
its derivative are integrable, with no support or differentiability assumption on
the coefficient outside the interval. -/
theorem finite_interval_scalar_product_rule_integrable
    {a b : ℝ} (_hab : a < b) (ρ ρD η : ℝ → ℝ)
    (hρ : ∀ t ∈ Icc a b, HasDerivAt ρ (ρD t) t)
    (hρD : ContinuousOn ρD (Icc a b))
    (hη : ContDiff ℝ ∞ η) :
    Integrable (fun t => deriv η t * ρ t) (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => η t * ρD t) (volume.restrict (Ioo a b)) := by
  have hρcont : ContinuousOn ρ (Icc a b) := by
    intro t ht
    exact (hρ t ht).continuousAt.continuousWithinAt
  have hηD : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  constructor
  · exact ((hηD.continuous.continuousOn.mul hρcont).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  · exact ((hη.continuous.continuousOn.mul hρD).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self

/-- Finite-interval integration by parts when the test is supported strictly inside
`(a,b)`. The coefficient is only required to have a continuous derivative on
`[a,b]`; it need not be compactly supported or smooth away from that interval. -/
theorem finite_interval_scalar_product_rule
    {a b : ℝ} (hab : a < b) (ρ ρD η : ℝ → ℝ)
    (hρ : ∀ t ∈ Icc a b, HasDerivAt ρ (ρD t) t)
    (hρD : ContinuousOn ρD (Icc a b))
    (hη : ContDiff ℝ ∞ η) (_hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ Ioo a b) :
    -(∫ t in Ioo a b, deriv η t * ρ t) =
      ∫ t in Ioo a b, η t * ρD t := by
  have hηD : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hηDint : IntervalIntegrable (deriv η) volume a b :=
    hηD.continuous.continuousOn.intervalIntegrable_of_Icc hab.le
  have hρDint : IntervalIntegrable ρD volume a b :=
    hρD.intervalIntegrable_of_Icc hab.le
  have hηderiv : ∀ t ∈ uIcc a b, HasDerivAt η (deriv η t) t := by
    intro t _ht
    exact (hη.differentiable (by simp) t).hasDerivAt
  have hρderiv : ∀ t ∈ uIcc a b, HasDerivAt ρ (ρD t) t := by
    intro t ht
    have ht' : t ∈ Icc a b := by
      simpa only [uIcc_of_le hab.le] using ht
    exact hρ t ht'
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := b) hηderiv hρderiv hηDint hρDint
  have hηa : η a = 0 := image_eq_zero_of_notMem_tsupport
    (fun ha => (hηI ha).1.false)
  have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport
    (fun hb => (hηI hb).2.false)
  have hparts0 : (∫ t in a..b, η t * ρD t) =
      -(∫ t in a..b, deriv η t * ρ t) := by
    simpa only [hηa, hηb, zero_mul, sub_self, zero_sub] using hparts
  have hleft : (∫ t in a..b, deriv η t * ρ t) =
      ∫ t in Ioo a b, deriv η t * ρ t := by
    calc
      _ = ∫ t in Ioc a b, deriv η t * ρ t :=
        intervalIntegral.integral_of_le hab.le
      _ = _ := integral_Ioc_eq_integral_Ioo
  have hright : (∫ t in a..b, η t * ρD t) =
      ∫ t in Ioo a b, η t * ρD t := by
    calc
      _ = ∫ t in Ioc a b, η t * ρD t :=
        intervalIntegral.integral_of_le hab.le
      _ = _ := integral_Ioc_eq_integral_Ioo
  rw [hleft, hright] at hparts0
  exact hparts0.symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational
