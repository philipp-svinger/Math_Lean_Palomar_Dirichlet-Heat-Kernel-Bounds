/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages

/-! The physical and normalized cylinder mean oscillations are identical. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

private theorem spacetimeAffine_average_preimage
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) (R s : ℝ)
    (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (SpaceTime d)) (hA : MeasurableSet A) (u : SpaceTime d → ℝ) :
    (⨍ z in spacetimeAffine t₀ x₀ R s hR O ⁻¹' A, u (spacetimeAffine t₀ x₀ R s hR O z)) =
      ⨍ z in A, u z := by
  let P := spacetimeAffine t₀ x₀ R s hR O
  let μ := (volume : Measure (SpaceTime d)).restrict (P ⁻¹' A)
  let ν := (volume : Measure (SpaceTime d)).restrict A
  let c := ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹)
  have hc : 0 < c.toReal := by
    rw [show c = ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) from rfl,
      ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hMap : Measure.map P μ = c • ν := spacetimeAffine_map_restrict t₀ x₀ R s hR O A hA
  have hVol : μ univ = c * ν univ := by
    have he := congrArg (fun m : Measure (SpaceTime d) => m univ) hMap
    rwa [Measure.map_apply P.continuous.measurable MeasurableSet.univ, preimage_univ,
      smul_apply, smul_eq_mul] at he
  have hInt : (∫ z, u (P z) ∂μ) = c.toReal * ∫ z, u z ∂ν := by
    calc
      _ = ∫ z, u z ∂Measure.map P μ := (integral_map_equiv P.toMeasurableEquiv u).symm
      _ = _ := by rw [hMap, integral_smul_measure, smul_eq_mul]
  change (⨍ z, u (P z) ∂μ) = ⨍ z, u z ∂ν
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, hInt]
  have hReal : μ.real univ = c.toReal * ν.real univ := by
    rw [measureReal_def, hVol, ENNReal.toReal_mul, measureReal_def]
  rw [hReal, mul_inv_rev]
  calc
    _ = (ν.real univ)⁻¹ * (c.toReal⁻¹ * c.toReal) * ∫ z, u z ∂ν := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc.ne', mul_one]

/-- Normalize a backward interval of any relative radius. -/
theorem timeAffine_preimage_backwardInterval_scaled
    (s t₀ R r : ℝ) (hR : 0 < R) (hr : 0 ≤ r) :
    timeAffine t₀ R s hR ⁻¹' backwardInterval s t₀ (R * r) = backwardInterval s 0 r := by
  have hR₂ := (Real.rpow_pos_of_pos hR (2 * s)).ne'
  simp only [backwardInterval, timeAffine_preimage_Ioo, timeAffine_symm_apply,
    sub_self, mul_zero, zero_sub, sub_sub_cancel_left, Real.mul_rpow hR.le hr,
    mul_neg, ← mul_assoc, inv_mul_cancel₀ hR₂, one_mul]

/-- The physical backward cylinder of radius `R * ρ` pulls back to a
backward cylinder of radius `ρ` under the affine map at scale `R`. -/
theorem spacetimeAffine_preimage_centeredCylinder_mul_radius
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) {ρ : ℝ} (hρ : 0 < ρ) :
    spacetimeAffine t₀ x₀ R s hR O ⁻¹'
        centeredCylinder s (univ : Set (Space d)) t₀ x₀ (R * ρ) =
      centeredCylinder s univ 0 0 ρ := by
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hBall := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) ρ
  have hBall' : spatialAffine x₀ R hR O ⁻¹' ball x₀ (R * ρ) = ball (0 : Space d) ρ := by
    simpa only [spatialAffine_apply, map_zero, smul_zero, add_zero] using hBall
  ext ⟨t, x⟩
  simp only [mem_preimage, centeredCylinder, univ_inter, mem_prod, backwardInterval, mem_Ioo]
  change ((t₀ - (R * ρ) ^ (2 * s) < t₀ + R ^ (2 * s) * t ∧ t₀ + R ^ (2 * s) * t < t₀) ∧
    spatialAffine x₀ R hR O x ∈ ball x₀ (R * ρ)) ↔
      (0 - ρ ^ (2 * s) < t ∧ t < 0) ∧ x ∈ ball (0 : Space d) ρ
  rw [show spatialAffine x₀ R hR O x ∈ ball x₀ (R * ρ) ↔ x ∈ ball (0 : Space d) ρ from
    Set.ext_iff.mp hBall' x, Real.mul_rpow hR.le hρ.le, zero_sub]
  have hPast : t₀ - R ^ (2 * s) * ρ ^ (2 * s) < t₀ + R ^ (2 * s) * t ↔
      -(ρ ^ (2 * s)) < t := by
    rw [sub_eq_add_neg, add_lt_add_iff_left, ← mul_neg, mul_lt_mul_iff_right₀ hRpow]
  have hTop : t₀ + R ^ (2 * s) * t < t₀ ↔ t < 0 := by
    calc
      _ ↔ t₀ + R ^ (2 * s) * t < t₀ + R ^ (2 * s) * 0 := by simp only [mul_zero, add_zero]
      _ ↔ _ := (add_lt_add_iff_left t₀).trans (mul_lt_mul_iff_right₀ hRpow)
  rw [hPast, hTop]

/-- Parabolic scaling preserves the genuine normalized absolute deviation
about the cylinder's own mean. -/
theorem cylinderMeanOscillation_spacetimeAffine
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) {ρ : ℝ} (hρ : 0 < ρ)
    (u : SpaceTime d → ℝ) :
    cylinderMeanOscillation s univ 0 0 ρ (fun z => u (spacetimeAffine t₀ x₀ R s hR O z)) =
      cylinderMeanOscillation s univ t₀ x₀ (R * ρ) u := by
  let A := centeredCylinder s (univ : Set (Space d)) t₀ x₀ (R * ρ)
  have hA : MeasurableSet A := measurableSet_centeredCylinder s MeasurableSet.univ t₀ x₀ _
  have hPre := spacetimeAffine_preimage_centeredCylinder_mul_radius t₀ x₀ R s hR O hρ
  have hMean : cylinderAverage s univ 0 0 ρ
      (fun z => u (spacetimeAffine t₀ x₀ R s hR O z)) =
        cylinderAverage s univ t₀ x₀ (R * ρ) u := by
    unfold cylinderAverage
    rw [← hPre]
    exact spacetimeAffine_average_preimage t₀ x₀ R s hR O A hA u
  unfold cylinderMeanOscillation
  rw [hMean, ← hPre]
  exact spacetimeAffine_average_preimage t₀ x₀ R s hR O A hA
    (fun z => |u z - cylinderAverage s univ t₀ x₀ (R * ρ) u|)

end MathLeanDirichletHeatKernelBounds.Internal
