/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ScalarProductRule
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Finite-interval product rules for affine paths in a real normed space. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Interval ContDiff Topology

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- Scalar coefficient data with a genuine derivative on the whole closed interval. -/
structure FiniteIntervalC1ScalarPath (a b : ℝ) where
  value : ℝ → ℝ
  derivative : ℝ → ℝ
  derivative_hasDerivAt :
    ∀ t ∈ Icc a b, HasDerivAt value (derivative t) t
  derivative_continuousOn : ContinuousOn derivative (Icc a b)

/-- The affine path determined by two scalar coefficient paths and fixed vectors. -/
def finiteIntervalAffinePath {a b : ℝ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H) : ℝ → H :=
  fun t => χ.value t • ψ + β.value t • g

/-- The coefficient-wise derivative data for an affine path. -/
def finiteIntervalAffineDerivativePath {a b : ℝ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H) : ℝ → H :=
  fun t => χ.derivative t • ψ + β.derivative t • g

/-- Actual continuity on the closed interval follows from the coefficient derivative data. -/
theorem finite_interval_affine_path_continuousOn
    {a b : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H) :
    ContinuousOn (finiteIntervalAffinePath χ β ψ g) (Icc a b) := by
  have hχ : ContinuousOn χ.value (Icc a b) := by
    intro t ht
    exact (χ.derivative_hasDerivAt t ht).continuousAt.continuousWithinAt
  have hβ : ContinuousOn β.value (Icc a b) := by
    intro t ht
    exact (β.derivative_hasDerivAt t ht).continuousAt.continuousWithinAt
  change ContinuousOn (fun t => χ.value t • ψ + β.value t • g) (Icc a b)
  exact (hχ.smul continuousOn_const).add (hβ.smul continuousOn_const)

/-- The affine path is square-integrable on the open finite interval. -/
theorem finite_interval_affine_path_memLp_two
    {a b : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H) :
    MemLp (finiteIntervalAffinePath χ β ψ g) 2 (volume.restrict (Ioo a b)) := by
  let h := finiteIntervalAffinePath χ β ψ g
  have hc : ContinuousOn h (Icc a b) := finite_interval_affine_path_continuousOn χ β ψ g
  have hm : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    hc.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  have hbnd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖h t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC (h t) (mem_image_of_mem h (Ioo_subset_Icc_self ht))
  exact MemLp.of_bound hm C hbnd

/-- The affine path has its genuine right-hand initial limit at the left endpoint. -/
theorem finite_interval_affine_path_tendsto_right
    {a b : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hab : a < b) (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H) :
    Tendsto (finiteIntervalAffinePath χ β ψ g) (𝓝[>] a)
      (𝓝 (finiteIntervalAffinePath χ β ψ g a)) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hχ : ContinuousAt χ.value a := (χ.derivative_hasDerivAt a ha).continuousAt
  have hβ : ContinuousAt β.value a := (β.derivative_hasDerivAt a ha).continuousAt
  have hp : ContinuousAt (finiteIntervalAffinePath χ β ψ g) a := by
    change ContinuousAt (fun t => χ.value t • ψ + β.value t • g) a
    exact (hχ.smul continuousAt_const).add (hβ.smul continuousAt_const)
  exact hp.tendsto.mono_left nhdsWithin_le_nhds

private theorem finite_interval_affine_scalar_hasDerivAt
    {a b : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H) (L : H →L[ℝ] ℝ) :
    ∀ t ∈ Icc a b,
      HasDerivAt (fun x => L (finiteIntervalAffinePath χ β ψ g x))
        (L (finiteIntervalAffineDerivativePath χ β ψ g t)) t := by
  intro t ht
  have hsum : HasDerivAt
      (fun x => χ.value x * L ψ + β.value x * L g)
      (χ.derivative t * L ψ + β.derivative t * L g) t := by
    exact ((χ.derivative_hasDerivAt t ht).mul_const (L ψ)).add
      ((β.derivative_hasDerivAt t ht).mul_const (L g))
  simpa [finiteIntervalAffinePath, finiteIntervalAffineDerivativePath,
    map_add, map_smul, smul_eq_mul] using hsum

private theorem finite_interval_affine_scalar_derivative_continuousOn
    {a b : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H) (L : H →L[ℝ] ℝ) :
    ContinuousOn (fun t => L (finiteIntervalAffineDerivativePath χ β ψ g t))
      (Icc a b) := by
  have hsum : ContinuousOn
      (fun t => χ.derivative t * L ψ + β.derivative t * L g) (Icc a b) :=
    (χ.derivative_continuousOn.mul_const (L ψ)).add
      (β.derivative_continuousOn.mul_const (L g))
  simpa [finiteIntervalAffineDerivativePath, map_add, map_smul, smul_eq_mul] using hsum

/-- Both scalar products needed for integration by parts are integrable. -/
theorem finite_interval_affine_product_rule_integrable
    {a b : ℝ} (hab : a < b) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H)
    (L : H →L[ℝ] ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) :
    Integrable (fun t => deriv η t * L (finiteIntervalAffinePath χ β ψ g t))
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => η t *
        L (finiteIntervalAffineDerivativePath χ β ψ g t))
        (volume.restrict (Ioo a b)) := by
  let ρ : ℝ → ℝ := fun t => L (finiteIntervalAffinePath χ β ψ g t)
  let ρD : ℝ → ℝ := fun t => L (finiteIntervalAffineDerivativePath χ β ψ g t)
  have h := finite_interval_scalar_product_rule_integrable hab ρ ρD η
    (finite_interval_affine_scalar_hasDerivAt χ β ψ g L) (by
      simpa only [ρD] using finite_interval_affine_scalar_derivative_continuousOn χ β ψ g L) hη
  simpa only [ρ, ρD] using h

/-- Scalarized integration by parts for an affine normed-space path. The coefficient paths
are only C¹ on `[a,b]`; the test is smooth and compactly supported in `(a,b)`. -/
theorem finite_interval_affine_product_rule
    {a b : ℝ} (hab : a < b) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H)
    (L : H →L[ℝ] ℝ) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ Ioo a b) :
    -(∫ t in Ioo a b, deriv η t * L (finiteIntervalAffinePath χ β ψ g t)) =
      ∫ t in Ioo a b, η t *
        L (finiteIntervalAffineDerivativePath χ β ψ g t) := by
  let ρ : ℝ → ℝ := fun t => L (finiteIntervalAffinePath χ β ψ g t)
  let ρD : ℝ → ℝ := fun t => L (finiteIntervalAffineDerivativePath χ β ψ g t)
  have hparts := finite_interval_scalar_product_rule hab ρ ρD η
    (finite_interval_affine_scalar_hasDerivAt χ β ψ g L) (by
      simpa only [ρD] using finite_interval_affine_scalar_derivative_continuousOn χ β ψ g L)
    hη hηc hηI
  simpa only [ρ, ρD] using hparts

end MathLeanDirichletHeatKernelBounds.Internal.Variational
