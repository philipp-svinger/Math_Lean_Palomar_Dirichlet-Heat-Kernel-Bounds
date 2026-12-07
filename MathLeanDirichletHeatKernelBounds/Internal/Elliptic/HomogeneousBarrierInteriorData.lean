/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailRadiusComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! The actual homogeneous residual at the parent barrier quotient mean. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

/-- Subtracting the original parent quotient mean times the stationary
harmonic barrier yields the original homogeneous residual. Its physical
mass and widened ordinary tail are paid for by the original quotient excess. -/
theorem homogeneous_barrier_shift_depth_data
    {d : ℕ} (hd : 0 < d) {s t₀ R depth J T : ℝ}
    (_hs : 0 < s) (hR : 0 < R) (hDepth : 0 < depth) (hJ : 0 < J) (hT : 0 ≤ T)
    (K : Kernel d) (x₀ : Space d) (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    let Q := I ×ˢ B
    let q (z : SpaceTime d) := u z / ψ z.2
    let c := ⨍ z in Q, q z ∂volume
    let U (z : SpaceTime d) := u z - c * ψ z.2
    let p := (d : ℝ) + 2 * s
    let X := (∫ z in Q, |q z - c|) + depth ^ (-s) * R ^ p * T
    IsWeakSolution s K I B u 0 →
    IsWeakSolution s K I B (fun z => ψ z.2) 0 →
    IntegrableOn q Q volume →
    (∀ x ∈ B, 0 < ψ x ∧ ψ x ≤ J * depth ^ s) →
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
    IsWeakSolution s K I B U 0 ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        tail s (R / 2) x₀ U t ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * s) * T)) ∧
      R ^ (-p) * (eLpNorm U 1 (volume.restrict Q)).toReal + (2 : ℝ) ^ (2 * s) * T ≤
        (J + (2 : ℝ) ^ (2 * s)) * depth ^ s * R ^ (-p) * X := by
  intro I B Q q c U p X hu hψ hq hψB hTail
  have huShift : IsWeakSolution s K I B U 0 := by
    have hScaled := Variational.publicWeakSolution_const_mul_sources hψ c
    have hh := Variational.publicWeakSolution_sub_sources hu hScaled
    simpa only [U, Pi.zero_apply, mul_zero, sub_zero,
      show (fun _ : SpaceTime d => (0 : ℝ)) = 0 from rfl] using hh
  have hTail' : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s (R / 2) x₀ U t ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * s) * T) := by
    filter_upwards [hTail] with t ht
    have h := tail_le_scaled_tail_of_radius_le s (R / 4) (R / 2) (by positivity)
      (by linarith) x₀ U t
    have hRatio : (R / 2) / (R / 4) = 2 := by field_simp [hR.ne']; norm_num
    rw [hRatio] at h
    rw [ENNReal.ofReal_mul (by positivity)]
    exact h.trans (mul_le_mul_of_nonneg_left ht bot_le)
  refine ⟨huShift, hTail', ?_⟩
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  let A := ∫ z in Q, |q z - c|
  have hVol : (volume : Measure (SpaceTime d)) Q ≠ ∞ := by
    rw [show Q = backwardInterval s t₀ R ×ˢ ball x₀ R from rfl,
      interior_cylinder_volume_eq hd s t₀ x₀ hR]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hVol
  have hMeas : AEStronglyMeasurable U μ := huShift.2.2.2.1.mono_measure
    (Measure.restrict_mono_set _ (prod_mono_right (subset_univ B)))
  have hqAbs : Integrable (fun z => |q z - c|) μ := (hq.sub (integrable_const c)).abs
  have hDom : ∀ᵐ z ∂μ, |U z| ≤ (J * depth ^ s) * |q z - c| := by
    have hSet : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_ball
    filter_upwards [ae_restrict_mem hSet] with z hz
    obtain ⟨hp, hpBound⟩ := hψB z.2 hz.2
    have hEq : U z = ψ z.2 * (q z - c) := by
      dsimp only [U, q]
      field_simp [hp.ne']
    rw [hEq, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hpBound (abs_nonneg _)
  have hDomInt := hqAbs.const_mul (J * depth ^ s)
  have huInt : Integrable U μ := hDomInt.mono' hMeas (by
    simpa only [Real.norm_eq_abs] using hDom)
  have hMass : (eLpNorm U 1 μ).toReal ≤ J * depth ^ s * A := by
    rw [eLpNorm_one_eq_lintegral_eNorm hMeas]
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
      huInt.abs.aestronglyMeasurable]
    exact (integral_mono_ae huInt.abs hDomInt hDom).trans_eq (integral_const_mul _ _)
  have he : depth ^ s * R ^ (-p) * X = depth ^ s * R ^ (-p) * A + T := by
    have h₁ : depth ^ s * depth ^ (-s) = 1 := by
      rw [← Real.rpow_add hDepth, add_neg_cancel, Real.rpow_zero]
    have h₂ : R ^ (-p) * R ^ p = 1 := by
      rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
    change depth ^ s * R ^ (-p) * (A + depth ^ (-s) * R ^ p * T) = _
    calc
      _ = depth ^ s * R ^ (-p) * A + (depth ^ s * depth ^ (-s)) * (R ^ (-p) * R ^ p) * T := by ring
      _ = _ := by rw [h₁, h₂]; ring
  have hA : 0 ≤ A := integral_nonneg (fun _ => abs_nonneg _)
  have hScaled := mul_le_mul_of_nonneg_left hMass (Real.rpow_nonneg hR.le (-p))
  rw [show (J + (2 : ℝ) ^ (2 * s)) * depth ^ s * R ^ (-p) * X =
      (J + (2 : ℝ) ^ (2 * s)) * (depth ^ s * R ^ (-p) * X) by ring, he]
  linarith only [hScaled, mul_nonneg hJ.le hT,
    show 0 ≤ (2 : ℝ) ^ (2 * s) * (depth ^ s * R ^ (-p) * A) by positivity]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
