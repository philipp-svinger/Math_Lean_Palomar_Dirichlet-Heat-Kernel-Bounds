/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.NormScaling

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The public L² data norm is transported with its actual rescaled representative. -/
theorem public_L2_data {d : ℕ} (I : Set ℝ) (D : Set (Space d))
    (hI : MeasurableSet I) (hD : MeasurableSet D)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R s a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    mixedLpNorm 2 2 (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => a⁻¹ * u (timeAffine t₀ R s hR z.1,
        spatialAffine x₀ R hR O z.2)) =
      ENNReal.ofReal a⁻¹ *
        (ENNReal.ofReal ((R ^ (2 * s))⁻¹) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / 2 : ℝ)) *
        mixedLpNorm 2 2 I D u := by
  simpa only [invExponent_two] using
    mixedLpNorm_rescaled_data 2 2 I D hI hD u hu t₀ x₀ R s a hR ha O

/-- The product-space public L² data norm inherits the mixed scaling identity. -/
theorem product_L2_data {d : ℕ} (I : Set ℝ) (D : Set (Space d))
    (hI : MeasurableSet I) (hD : MeasurableSet D)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R s a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    eLpNorm
      (fun z => a⁻¹ * u (timeAffine t₀ R s hR z.1,
        spatialAffine x₀ R hR O z.2)) 2
      ((volume : Measure (SpaceTime d)).restrict
        ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ
          (spatialAffine x₀ R hR O ⁻¹' D))) =
      ENNReal.ofReal a⁻¹ *
        (ENNReal.ofReal ((R ^ (2 * s))⁻¹) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / 2 : ℝ)) *
        eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
  have hm : Measurable (fun z : SpaceTime d =>
      a⁻¹ * u (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) := by
    apply measurable_const.mul
    apply hu.comp
    fun_prop
  rw [← mixedLpNorm_two_two_eq_prod
    (timeAffine t₀ R s hR ⁻¹' I) (spatialAffine x₀ R hR O ⁻¹' D) _ hm,
    ← mixedLpNorm_two_two_eq_prod I D u hu]
  exact public_L2_data I D hI hD u hu t₀ x₀ R s a hR ha O

end MathLeanDirichletHeatKernelBounds.Internal.NormScaling
