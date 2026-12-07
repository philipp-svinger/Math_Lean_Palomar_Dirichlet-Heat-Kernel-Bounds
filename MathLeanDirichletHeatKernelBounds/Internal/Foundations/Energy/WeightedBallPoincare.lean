/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.WeightedVarianceEnergy

/-! The elliptic weighted-ball Poincaré estimate used by the logarithmic BMO step. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter Metric Set
open scoped ENNReal

theorem weighted_ball_poincare_kernel_energy
    {d : ℕ} (hd : 0 < d) {s lambda Lambda R : ℝ}
    (hs : 0 < s) (_hsUpper : s < 1)
    (hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
    (x₀ : Space d) (t : ℝ) (hR : 0 < R)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (w : Space d → ℝ) (hw : Measurable w)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_le_one : ∀ x, w x ≤ 1)
    (hw_core : ∀ x, x ∈ ball x₀ (R / 2) → w x = 1)
    (v : Space d → ℝ) (hv_meas : Measurable v)
    (hv : MemLp v 2
      (((volume : Measure (Space d)).restrict (ball x₀ R)).withDensity
        (fun x => ENNReal.ofReal (w x)))) :
    let nu : Measure (Space d) :=
      (volume : Measure (Space d)).restrict (ball x₀ R)
    let mu : Measure (Space d) :=
      nu.withDensity (fun x => ENNReal.ofReal (w x))
    IsFiniteMeasure mu ∧
      0 < (volume : Measure (Space d)).real (ball x₀ (R / 2)) ∧
      (volume : Measure (Space d)).real (ball x₀ (R / 2)) ≤ mu.real Set.univ ∧
      ENNReal.ofReal
          (∫ x, (v x - ⨍ y, v y ∂mu) ^ 2 ∂mu) ≤
        ENNReal.ofReal
            ((2 * R) ^ ((d : ℝ) + 2 * s) /
              (2 * lambda * (volume : Measure (Space d)).real (ball x₀ (R / 2)))) *
          ∫⁻ z : Space d × Space d,
            ENNReal.ofReal
              (min (w z.1) (w z.2) * (v z.1 - v z.2) ^ 2) * K t z.1 z.2
            ∂(nu.prod nu) := by
  let nu : Measure (Space d) :=
    (volume : Measure (Space d)).restrict (ball x₀ R)
  let rho : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (w x)
  let mu : Measure (Space d) := nu.withDensity rho
  change IsFiniteMeasure mu ∧
    0 < (volume : Measure (Space d)).real (ball x₀ (R / 2)) ∧
    (volume : Measure (Space d)).real (ball x₀ (R / 2)) ≤ mu.real Set.univ ∧
    ENNReal.ofReal
        (∫ x, (v x - ⨍ y, v y ∂mu) ^ 2 ∂mu) ≤
      ENNReal.ofReal
          ((2 * R) ^ ((d : ℝ) + 2 * s) /
            (2 * lambda * (volume : Measure (Space d)).real (ball x₀ (R / 2)))) *
        ∫⁻ z : Space d × Space d,
          ENNReal.ofReal
            (min (w z.1) (w z.2) * (v z.1 - v z.2) ^ 2) * K t z.1 z.2
          ∂(nu.prod nu)
  have hRhalf : 0 < R / 2 := by linarith
  have hcore_subset : ball x₀ (R / 2) ⊆ ball x₀ R :=
    ball_subset_ball (by linarith)
  have hnu_finite : IsFiniteMeasure nu :=
    isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x₀ hR).2.ne
  have hrho_le_one : ∀ x, rho x ≤ 1 := by
    intro x
    dsimp [rho]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hw_le_one x)
  have hmu_le_nu : mu ≤ nu := by
    change nu.withDensity rho ≤ nu
    calc
      nu.withDensity rho ≤ nu.withDensity 1 :=
        withDensity_mono (Eventually.of_forall hrho_le_one)
      _ = nu := withDensity_one
  have hmu_finite : IsFiniteMeasure mu := isFiniteMeasure_of_le nu hmu_le_nu
  have hrho_core : rho =ᵐ[nu.restrict (ball x₀ (R / 2))] fun _ => 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp only [rho, hw_core x hx, ENNReal.ofReal_one]
  have hmu_core : mu (ball x₀ (R / 2)) =
      (volume : Measure (Space d)) (ball x₀ (R / 2)) := by
    change (nu.withDensity rho) (ball x₀ (R / 2)) = _
    rw [withDensity_apply rho measurableSet_ball]
    rw [lintegral_congr_ae hrho_core]
    calc
      (∫⁻ x in ball x₀ (R / 2), (1 : ℝ≥0∞) ∂nu) =
          nu (ball x₀ (R / 2)) := setLIntegral_one _
      _ = (volume : Measure (Space d)) (ball x₀ (R / 2)) := by
        dsimp [nu]
        rw [Measure.restrict_apply measurableSet_ball,
          Set.inter_eq_left.mpr hcore_subset]
  have hcore_volume_pos :
      0 < (volume : Measure (Space d)).real (ball x₀ (R / 2)) := by
    rw [ball_volume_real_eq_radius_pow hd x₀ hRhalf]
    exact mul_pos (pow_pos hRhalf _) (unit_ball_volume_real_pos hd)
  have hcore_mass_enn :
      (volume : Measure (Space d)) (ball x₀ (R / 2)) ≤ mu Set.univ := by
    calc
      (volume : Measure (Space d)) (ball x₀ (R / 2)) = mu (ball x₀ (R / 2)) :=
        hmu_core.symm
      _ ≤ mu Set.univ := measure_mono (subset_univ _)
  have hcore_volume_ne_top :
      (volume : Measure (Space d)) (ball x₀ (R / 2)) ≠ ∞ :=
    (ball_volume_pos_finite x₀ hRhalf).2.ne
  have hmu_univ_ne_top : mu Set.univ ≠ ∞ := (measure_lt_top mu Set.univ).ne
  have hcore_mass :
      (volume : Measure (Space d)).real (ball x₀ (R / 2)) ≤ mu.real Set.univ := by
    rw [Measure.real_def, Measure.real_def]
    exact (ENNReal.toReal_le_toReal hcore_volume_ne_top hmu_univ_ne_top).2
      hcore_mass_enn
  let scale : ℝ := (2 * R) ^ ((d : ℝ) + 2 * s)
  let kappa : ℝ := lambda / scale
  have hexponent_nonneg : 0 ≤ (d : ℝ) + 2 * s := by
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    linarith
  have hscale_pos : 0 < scale := by
    dsimp [scale]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hbase_pos :
      0 < (2 * R) ^ ((d : ℝ) + 2 * s) := by
    simpa [scale] using hscale_pos
  have hkappa_pos : 0 < kappa := by
    dsimp [kappa]
    exact div_pos hlambda hscale_pos
  have hnu_prod : nu.prod nu =
      (volume : Measure (Space d × Space d)).restrict
        (ball x₀ R ×ˢ ball x₀ R) := by
    dsimp [nu]
    exact (space_pair_restrict_eq_prod (ball x₀ R) (ball x₀ R)).symm
  have hball_pair : ∀ᵐ z ∂(nu.prod nu),
      z.1 ∈ ball x₀ R ∧ z.2 ∈ ball x₀ R := by
    rw [hnu_prod]
    exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)
  have hkernel_lower : ∀ᵐ z ∂(nu.prod nu),
      z.1 ≠ z.2 → ENNReal.ofReal kappa ≤ K t z.1 z.2 := by
    filter_upwards [hball_pair] with z hz
    rcases z with ⟨x, y⟩
    intro hxy
    have hnorm : 0 < ‖x - y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hnorm_pow : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos hnorm _
    have hdist_pow :
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
          (2 * R) ^ ((d : ℝ) + 2 * s) := by
      exact Real.rpow_le_rpow hnorm.le
        (dist_le_two_radius_of_mem_ball hz.1 hz.2) hexponent_nonneg
    have hratio :
        kappa ≤ lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
      dsimp [kappa, scale]
      exact div_le_div_of_nonneg_left hlambda.le hnorm_pow hdist_pow
    exact (ENNReal.ofReal_le_ofReal hratio).trans (hK.2.2 t x y hxy).1
  let variance : ℝ :=
    ∫ x, (v x - ⨍ y, v y ∂mu) ^ 2 ∂mu
  let pairEnergy : ℝ≥0∞ :=
    ∫⁻ z : Space d × Space d,
      ENNReal.ofReal
        (min (w z.1) (w z.2) * (v z.1 - v z.2) ^ 2) * K t z.1 z.2
      ∂(nu.prod nu)
  let A : ℝ := 2 * kappa *
    (volume : Measure (Space d)).real (ball x₀ (R / 2))
  have hvariance_nonneg : 0 ≤ variance := by
    dsimp [variance]
    exact integral_nonneg (fun x => sq_nonneg _)
  have hA_pos : 0 < A := by
    dsimp [A]
    positivity
  have hA_le : A ≤ 2 * kappa * mu.real Set.univ := by
    dsimp [A]
    exact mul_le_mul_of_nonneg_left hcore_mass (by positivity)
  have hAvariance_le : A * variance ≤
      (2 * kappa * mu.real Set.univ) * variance :=
    mul_le_mul_of_nonneg_right hA_le hvariance_nonneg
  have hscalar :
      ENNReal.ofReal (2 * kappa * mu.real Set.univ * variance) ≤ pairEnergy := by
    simpa only [variance, pairEnergy, mu] using
      weighted_variance_kernel_energy nu w hw hw_nonneg hw_le_one
        v hv_meas hv kappa hkappa_pos.le (fun x y => K t x y) hkernel_lower
  have hscaled : ENNReal.ofReal (A * variance) ≤ pairEnergy := by
    calc
      ENNReal.ofReal (A * variance) ≤
          ENNReal.ofReal ((2 * kappa * mu.real Set.univ) * variance) :=
        ENNReal.ofReal_le_ofReal hAvariance_le
      _ ≤ pairEnergy := hscalar
  have hAinv : A⁻¹ =
      (2 * R) ^ ((d : ℝ) + 2 * s) /
        (2 * lambda * (volume : Measure (Space d)).real (ball x₀ (R / 2))) := by
    dsimp [A, kappa, scale]
    field_simp [ne_of_gt hbase_pos, ne_of_gt hlambda,
      ne_of_gt hcore_volume_pos]
  have hfactor : ENNReal.ofReal variance =
      ENNReal.ofReal A⁻¹ * ENNReal.ofReal (A * variance) := by
    calc
      ENNReal.ofReal variance = ENNReal.ofReal (A⁻¹ * (A * variance)) := by
        congr 1
        field_simp [ne_of_gt hA_pos]
      _ = ENNReal.ofReal A⁻¹ * ENNReal.ofReal (A * variance) :=
        ENNReal.ofReal_mul (inv_nonneg.mpr hA_pos.le)
  have hfinal :
      ENNReal.ofReal variance ≤
        ENNReal.ofReal
            ((2 * R) ^ ((d : ℝ) + 2 * s) /
              (2 * lambda * (volume : Measure (Space d)).real (ball x₀ (R / 2)))) *
          pairEnergy := by
    calc
      ENNReal.ofReal variance =
          ENNReal.ofReal A⁻¹ * ENNReal.ofReal (A * variance) := hfactor
      _ ≤ ENNReal.ofReal A⁻¹ * pairEnergy :=
        mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = _ := by rw [← hAinv]
  exact ⟨hmu_finite, hcore_volume_pos, hcore_mass, by
    simpa only [variance, pairEnergy] using hfinal⟩

end MathLeanDirichletHeatKernelBounds.Internal
