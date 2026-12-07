/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import Mathlib.MeasureTheory.Measure.Map

/-! Actual low-set measures under affine changes of variables, with only
restricted almost-everywhere measurability of the original function. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

/-- A low set on a measurable cylinder has the exact parabolic Jacobian after
pullback. The measurable model is chosen inside the proof; no measurability
assumption outside the original cylinder is needed. Infinite measures are allowed. -/
theorem spacetimeAffine_lowSet_measure {d : ℕ}
    (Q : Set (SpaceTime d)) (hQ : MeasurableSet Q)
    (u : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict Q))
    (M t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ((volume : Measure (SpaceTime d)).restrict
      (spacetimeAffine t₀ x₀ R s hR O ⁻¹' Q))
        {z | u (spacetimeAffine t₀ x₀ R s hR O z) < M} =
      ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) *
        ((volume : Measure (SpaceTime d)).restrict Q) {z | u z < M} := by
  let P := spacetimeAffine t₀ x₀ R s hR O
  let v : SpaceTime d → ℝ := hu.mk u
  have hv : Measurable v := hu.measurable_mk
  have hEq : u =ᵐ[volume.restrict Q] v := hu.ae_eq_mk
  have hPull := spacetimeAffine_ae_pull t₀ x₀ R s hR O Q hEq
  have hSource : (volume.restrict Q) {z | u z < M} =
      (volume.restrict Q) {z | v z < M} := by
    apply measure_congr
    filter_upwards [hEq] with z hz
    rw [hz]
  have hTarget : (volume.restrict (P ⁻¹' Q)) {z | u (P z) < M} =
      (volume.restrict (P ⁻¹' Q)) {z | v (P z) < M} := by
    apply measure_congr
    filter_upwards [hPull] with z hz
    have hzz : u (P z) = v (P z) := hz
    rw [hzz]
  have hModelSet : MeasurableSet {z | v z < M} := measurableSet_lt hv measurable_const
  have hModel : (volume.restrict (P ⁻¹' Q)) {z | v (P z) < M} =
      ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) *
        (volume.restrict Q) {z | v z < M} := by
    change (volume.restrict (P ⁻¹' Q)) (P ⁻¹' {z | v z < M}) = _
    rw [← Measure.map_apply P.continuous.measurable hModelSet,
      spacetimeAffine_map_restrict t₀ x₀ R s hR O Q hQ]
    rfl
  calc
    _ = (volume.restrict (P ⁻¹' Q)) {z | v (P z) < M} := hTarget
    _ = ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) *
        (volume.restrict Q) {z | v z < M} := hModel
    _ = _ := by rw [← hSource]

end MathLeanDirichletHeatKernelBounds.Internal
