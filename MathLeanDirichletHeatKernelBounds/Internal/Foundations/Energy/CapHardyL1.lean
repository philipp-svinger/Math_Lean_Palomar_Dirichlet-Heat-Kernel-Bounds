/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalHardy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformCapExteriorDensity

/-! A radius-uniform Hardy estimate at the actual distance of a ball cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set MeasureTheory
open scoped ENNReal

/-- Uniform exterior thickness of the parent set gives a weighted `L¹`
Hardy estimate at the cap's own distance, with factor `R^(d/2)`. -/
theorem hardy_zeroExterior_cap_l1_exists {d : ℕ} (hd : 0 < d) {s c : ℝ}
    (hs : 0 < s) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Space d)), IsOpen D → ExteriorMeasureDensityAllScales D c →
      ∀ (x : Space d) (R : ℝ), 0 < R → ∀ v : Space d → ℝ, MemHs s v →
      v =ᵐ[volume.restrict (D ∩ ball x R)ᶜ] 0 →
      let U := D ∩ ball x R
      let q : Space d → ℝ := fun y => |v y| / boundaryDistance U y ^ s
      IntegrableOn q U volume ∧
        (∫ y in U, q y) ≤
          C * R ^ ((d : ℝ) / 2) * Real.sqrt (fractionalEnergy s univ univ v).toReal := by
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let c₀ := min c (1 / 4)
  let A := c₀ ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) * V
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hc₀ : 0 < c₀ := lt_min hc (by norm_num)
  have hA : 0 < A := mul_pos (mul_pos (pow_pos hc₀ _) (Real.rpow_pos_of_pos (by norm_num) _)) hV
  refine ⟨Real.sqrt V / Real.sqrt A, div_pos (Real.sqrt_pos.2 hV) (Real.sqrt_pos.2 hA), ?_⟩
  intro D hD hden x R hR v hv hzero U q
  let μ := (volume : Measure (Space d)).restrict U
  have hU : IsOpen U := hD.inter isOpen_ball
  have hUB : U ⊆ ball x R := inter_subset_right
  have hne : Uᶜ.Nonempty := boundedDomain_compl_nonempty hd (isBounded_ball.subset hUB)
  have hVol : (volume : Measure (Space d)) U < ⊤ := (measure_mono hUB).trans_lt measure_ball_lt_top
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hVol.ne
  have hCapDen := ball_intersection_exteriorMeasureDensityAllScales_of_exterior hd hden x hR
  obtain ⟨hHardyInt, hHardy⟩ := hardy_zeroExterior_of_density_concrete
    hd hs hU hne hCapDen v hv hzero
  have hq0 (y : Space d) : 0 ≤ q y := div_nonneg (abs_nonneg _) (Real.rpow_nonneg
    (boundaryDistance_nonneg U y) _)
  have hqMeas : AEStronglyMeasurable q μ := by
    have hdMeas : Measurable (fun y => boundaryDistance U y ^ s) := by
      unfold boundaryDistance
      exact (continuous_infDist_pt Uᶜ).measurable.pow_const s
    have hAbs := continuous_abs.measurable.comp_aemeasurable hv.1.aemeasurable
    exact (hAbs.restrict.div hdMeas.aemeasurable).aestronglyMeasurable
  have hqSq : (fun y => q y ^ 2) =ᵐ[μ] (fun y => v y ^ 2 / boundaryDistance U y ^ (2 * s)) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    have hδ := boundaryDistance_pos hU hne hy
    dsimp only [q]
    rw [div_pow, sq_abs]
    have he : (boundaryDistance U y ^ s) ^ (2 : ℕ) = boundaryDistance U y ^ (2 * s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
      congr 1
      push_cast
      ring
    rw [he]
  have hq2 : MemLp q 2 μ := (memLp_two_iff_integrable_sq hqMeas).2 (hHardyInt.congr hqSq.symm)
  have hq1 : IntegrableOn q U volume := hq2.integrable (by norm_num)
  have hOne : MemLp (fun _ : Space d => (1 : ℝ)) 2 μ := memLp_const _
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (p := (2 : ℝ)) (q := (2 : ℝ)) (f := q) (g := fun _ : Space d => (1 : ℝ))
    Real.HolderConjugate.two_two (by simpa using hq2) (by simpa using hOne)
  have hIntegral : (∫ y in U, q y) ≤
      (∫ y in U, q y ^ 2) ^ (1 / 2 : ℝ) * (volume.real U) ^ (1 / 2 : ℝ) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hq0 _), abs_one, mul_one, Real.rpow_two, one_pow]
      at hCS
    simpa [μ, Measure.real_def] using hCS
  have hqEnergy : (∫ y in U, q y ^ 2) ≤ (fractionalEnergy s univ univ v).toReal / A :=
    (integral_congr_ae hqSq).le.trans hHardy
  have hVolume := ENNReal.toReal_mono measure_ball_lt_top.ne
    (measure_mono (μ := (volume : Measure (Space d))) hUB)
  rw [← Measure.real_def, ← Measure.real_def, ball_volume_real_eq_radius_pow hd x hR, mul_comm]
    at hVolume
  have hScale : Real.sqrt (V * R ^ d) = Real.sqrt V * R ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_mul hV.le, Real.sqrt_eq_rpow (R ^ d), ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 2
    ring
  refine ⟨hq1, ?_⟩
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hIntegral
  calc
    _ ≤ Real.sqrt (∫ y in U, q y ^ 2) * Real.sqrt (volume.real U) := hIntegral
    _ ≤ Real.sqrt ((fractionalEnergy s univ univ v).toReal / A) * Real.sqrt (V * R ^ d) :=
      mul_le_mul (Real.sqrt_le_sqrt hqEnergy) (Real.sqrt_le_sqrt hVolume)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [hScale, Real.sqrt_div ENNReal.toReal_nonneg]
      ring

end MathLeanDirichletHeatKernelBounds.Internal
