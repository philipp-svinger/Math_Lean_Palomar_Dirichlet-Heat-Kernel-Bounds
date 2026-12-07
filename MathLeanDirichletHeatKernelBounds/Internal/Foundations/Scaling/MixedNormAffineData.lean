/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling

/-! Mixed norm changes of variables for the actual almost-everywhere measurable data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

theorem mixedLpNorm_affine_of_aestronglyMeasurable
    {d : ℕ} (q r : ℝ≥0∞) {I : Set ℝ} {D : Set (Space d)}
    (hI : MeasurableSet I) (hD : MeasurableSet D)
    {u : SpaceTime d → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)))
    (t₀ : ℝ) (x₀ : Space d) {R s : ℝ} (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let T := timeAffine t₀ R s hR
    let S := spatialAffine x₀ R hR O
    let P := spacetimeAffine t₀ x₀ R s hR O
    mixedLpNorm q r (T ⁻¹' I) (S ⁻¹' D) (fun z => u (P z)) =
      (ENNReal.ofReal (R ^ (-(2 * s) * invExponent q)) *
        ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent r))) * mixedLpNorm q r I D u := by
  intro T S P
  let v := hu.mk u
  have hPull : (fun z => u (P z)) =ᵐ[volume.restrict ((T ⁻¹' I) ×ˢ (S ⁻¹' D))]
      (fun z => v (P z)) :=
    spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ D) hu.ae_eq_mk
  have h := mixedLpNorm_affine q r I D hI hD v hu.measurable_mk t₀ x₀ R s hR O
  rw [timeNormFactor_eq_rpow q R s hR, spatialNormFactor_eq_rpow r R hR] at h
  change mixedLpNorm q r (T ⁻¹' I) (S ⁻¹' D) (fun z => v (P z)) = _ at h
  rw [mixedLpNorm_congr_ae _ _ _ _ hPull, h, ← mixedLpNorm_congr_ae _ _ _ _ hu.ae_eq_mk]

theorem mixedLpNorm_top_two_affine
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) {R s : ℝ} (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    {I : Set ℝ} {D : Set (Space d)} (hI : MeasurableSet I) (hD : MeasurableSet D)
    {u : SpaceTime d → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ D))) :
    mixedLpNorm ∞ 2 (timeAffine t₀ R s hR ⁻¹' I) (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => u (spacetimeAffine t₀ x₀ R s hR O z)) =
      ENNReal.ofReal (R ^ (-(d : ℝ) / 2)) * mixedLpNorm ∞ 2 I D u := by
  simpa only [invExponent_top, invExponent_two, mul_zero, Real.rpow_zero, ENNReal.ofReal_one,
    one_mul, mul_one_div] using
    mixedLpNorm_affine_of_aestronglyMeasurable ∞ 2 hI hD hu t₀ x₀ (s := s) hR O

end MathLeanDirichletHeatKernelBounds.Internal
