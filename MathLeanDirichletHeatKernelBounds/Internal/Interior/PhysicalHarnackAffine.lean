/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import Mathlib.Tactic.Ring

/-! Joint-norm transport from the unit Harnack estimate to physical sets. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open scoped ENNReal

theorem spacetimeAffine_harnack_norm_bound
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) {R s : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) {A B : Set (SpaceTime d)} (hA : MeasurableSet A)
    {u : SpaceTime d → ℝ} (hu : AEStronglyMeasurable u (volume.restrict A))
    (p : ℝ≥0∞) (C : ℝ) :
    let P := spacetimeAffine t₀ x₀ R s hR O
    let uUnit : SpaceTime d → ℝ := fun z => u (P z)
    let α : ℝ := ((d : ℝ) + 2 * s) * invExponent p
    eLpNorm uUnit p (volume.restrict (P ⁻¹' A)) < ∞ →
    (∀ᵐ z ∂volume.restrict (P ⁻¹' B),
      eLpNorm uUnit p (volume.restrict (P ⁻¹' A)) ≤ ENNReal.ofReal (C * uUnit z)) →
    eLpNorm u p (volume.restrict A) < ∞ ∧
    ∀ᵐ z ∂volume.restrict B,
      eLpNorm u p (volume.restrict A) ≤ ENNReal.ofReal (C * R ^ α * u z) := by
  intro P uUnit α hFinite hBound
  have hRpow : 0 ≤ R ^ α := Real.rpow_nonneg hR.le _
  have hExp : 0 ≤ invExponent p := ENNReal.toReal_nonneg
  have h := spacetime_eLpNorm_affine_of_aestronglyMeasurable t₀ x₀ (s := s) hR O hA hu p
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hExp,
    ← Real.rpow_neg hR.le, ← Real.rpow_mul hR.le, neg_mul] at h
  have hScale : eLpNorm u p (volume.restrict A) =
      ENNReal.ofReal (R ^ α) * eLpNorm uUnit p (volume.restrict (P ⁻¹' A)) := by
    change eLpNorm uUnit p (volume.restrict (P ⁻¹' A)) =
      ENNReal.ofReal (R ^ (-α)) * eLpNorm u p (volume.restrict A) at h
    rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hRpow, ← Real.rpow_add hR, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hScale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFinite
  · filter_upwards [spacetimeAffine_ae_push t₀ x₀ R s hR O B hBound] with z hz
    have hz' : eLpNorm uUnit p (volume.restrict (P ⁻¹' A)) ≤ ENNReal.ofReal (C * u z) := by
      simpa only [uUnit, P, Homeomorph.apply_symm_apply] using hz
    rw [hScale]
    calc
      _ ≤ ENNReal.ofReal (R ^ α) * ENNReal.ofReal (C * u z) :=
        mul_le_mul_of_nonneg_left hz' bot_le
      _ = _ := by rw [← ENNReal.ofReal_mul hRpow]; congr 1; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
