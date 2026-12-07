/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicScalarProjection
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import Mathlib.Tactic.Ring

/-! Exact orthogonality and nontriviality under the projection's physical dilation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- On the unit cylinder the normalized residual is orthogonal to the rescaled profile and has
essential supremum at least one half. -/
theorem parabolic_normalized_projection_unit_invariants
    {d : ℕ} {s r a : ℝ} (hs : 0 < s) (hr : 0 < r) (ha : 0 < a)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ)
    (A : Set (Space d)) (hA : MeasurableSet A) (hAB : A ⊆ ball (0 : Space d) r)
    (hApos : 0 < (volume : Measure (Space d)) A) (m : ℝ) (hm : 0 < m)
    (hBelow : ∀ᵐ x ∂(volume : Measure (Space d)).restrict A, m ≤ ψ x) :
    let Q := Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
    MemLp u 2 (volume.restrict Q) →
    MemLp ψ 2 (volume.restrict (ball (0 : Space d) r)) →
    let q :=
      (∫ t in Ioo (-(r ^ (2 * s))) 0, ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
        (r ^ (2 * s) * ∫ x in ball (0 : Space d) r, ψ x ^ 2)
    let w (z : SpaceTime d) := u z - q * ψ z.2
    ENNReal.ofReal (a / 2) ≤ eLpNorm w ∞ (volume.restrict Q) →
    let Q₁ := Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1
    let v (z : SpaceTime d) := w (r ^ (2 * s) * z.1, r • z.2) / a
    let φ (x : Space d) := ψ (r • x) / r ^ s
    (∫ t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) 1, v (t, x) * φ x) = 0 ∧
      ENNReal.ofReal (1 / 2) ≤ eLpNorm v ∞ (volume.restrict Q₁) := by
  intro Q hu hψ q w hHigh Q₁ v φ
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine 0 (0 : Space d) r s hr O
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  let μ₁ := (volume : Measure (SpaceTime d)).restrict Q₁
  let b := ENNReal.ofReal ((r ^ ((d : ℝ) + 2 * s))⁻¹)
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.mpr
    (inv_pos.mpr (Real.rpow_pos_of_pos hr _))).ne'
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_ball
  have hPre : P ⁻¹' Q = Q₁ := by
    simpa only [P, Q, Q₁, centeredCylinder, backwardInterval, zero_sub, univ_inter]
      using spacetimeAffine_preimage_cylinder 0 (0 : Space d) r s hr O
  have hP (z : SpaceTime d) : P z = (r ^ (2 * s) * z.1, r • z.2) := by
    change (timeAffine 0 r s hr z.1, spatialAffine (0 : Space d) r hr O z.2) = _
    simp only [timeAffine_apply, spatialAffine_apply, O, LinearIsometryEquiv.coe_refl, id_eq,
      zero_add]
  have hMap : Measure.map P μ₁ = b • μ := by
    rw [show μ₁ = (volume : Measure (SpaceTime d)).restrict (P ⁻¹' Q) by rw [hPre]]
    exact spacetimeAffine_map_restrict 0 (0 : Space d) r s hr O Q hQ
  have hProjection := parabolic_scalar_projection_properties hs hr u hu ψ hψ A hA hAB hApos
    m hm hBelow
  let j (z : SpaceTime d) := w z * ψ z.2
  have hOrth : (∫ z, j z ∂μ) = 0 := hProjection.2.2.2.1
  have hj : Integrable j μ := hProjection.2.2.2.2.1 q
  have hjMap : Integrable j (Measure.map P μ₁) := by
    rw [hMap]
    exact hj.smul_measure ENNReal.ofReal_ne_top
  have hPInt : Integrable (fun z => j (P z)) μ₁ := hjMap.comp_measurable P.continuous.measurable
  have hPOrth : (∫ z, j (P z) ∂μ₁) = 0 := by
    rw [← integral_map P.continuous.measurable.aemeasurable hjMap.aestronglyMeasurable,
      hMap, integral_smul_measure, hOrth, smul_zero]
  have hProd (z : SpaceTime d) : v z * φ z.2 = (a⁻¹ * (r ^ s)⁻¹) * j (P z) := by
    simp only [v, φ, j, hP, div_eq_mul_inv]
    ring
  have hProduct : Integrable (fun z => v z * φ z.2) μ₁ := by
    simpa only [hProd] using hPInt.const_mul (a⁻¹ * (r ^ s)⁻¹)
  have hFubini : (∫ z, v z * φ z.2 ∂μ₁) =
      ∫ t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) 1, v (t, x) * φ x := by
    change Integrable _ (volume.restrict Q₁) at hProduct
    change (∫ z in Q₁, v z * φ z.2) = _
    simp only [Q₁, spacetime_restrict_eq_prod] at hProduct ⊢
    exact integral_prod _ hProduct
  constructor
  · rw [← hFubini]
    simp only [hProd, integral_const_mul, hPOrth, mul_zero]
  · have hψTime : AEStronglyMeasurable (fun z : SpaceTime d => ψ z.2) μ := by
      change AEStronglyMeasurable _ (volume.restrict Q)
      simp only [Q, spacetime_restrict_eq_prod]
      exact hψ.aestronglyMeasurable.comp_snd
    have hw : AEStronglyMeasurable w μ :=
      hu.aestronglyMeasurable.sub (hψTime.const_mul q)
    have hwMap : AEStronglyMeasurable w (Measure.map P μ₁) := by
      rw [hMap]
      exact hw.mono_ac Measure.smul_absolutelyContinuous
    have hNorm : eLpNorm (fun z => w (P z)) ∞ μ₁ = eLpNorm w ∞ μ := by
      calc
        _ = eLpNorm w ∞ (Measure.map P μ₁) :=
          (eLpNorm_map_measure hwMap P.continuous.measurable.aemeasurable).symm
        _ = _ := by rw [hMap, eLpNorm_smul_measure_of_ne_zero hb]; simp
    have hv : v = a⁻¹ • (fun z => w (P z)) := by
      funext z
      simp only [v, hP, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [hv, eLpNorm_const_smul, hNorm, Real.eNorm_eq_ofReal (inv_nonneg.mpr ha.le)]
    calc
      _ = ENNReal.ofReal (a⁻¹) * ENNReal.ofReal (a / 2) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ← mul_div_assoc,
          inv_mul_cancel₀ ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hHigh bot_le

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
