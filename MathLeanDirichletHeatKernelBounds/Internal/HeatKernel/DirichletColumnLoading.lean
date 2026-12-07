/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletInitialCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! The actual column data used at the positive split in the double
Harnack argument. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}
  {P Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}

/-- Testing the genuine backward evaluation with the ball indicator
gives exactly the mass of the corresponding forward column on that ball. -/
theorem ContinuousEndpointKernel.backward_ball_indicator_eq_column_mass
    (k : ContinuousEndpointKernel Ω P Q) (y : Ω) (x : Space d) {r : ℝ} (hr : 0 < r)
    (hBall : ball x r ⊆ Ω) :
    k.backward y (dirichletBallIndicatorLoading Ω x r hr) =
      ∫ z in ball x r, k.column y z := by
  let f := dirichletBallIndicatorLoading Ω x r hr
  have hInd := dirichletBallIndicatorLoading_ae_eq Ω x r hr
  calc
    _ = ∫ z in Ω, k.column y z * f z := ((k.column_data y).2.2 f).2
    _ = ∫ z in Ω, (ball x r).indicator (k.column y) z := by
      apply integral_congr_ae
      filter_upwards [hInd] with z hz
      rw [hz]
      by_cases h : z ∈ ball x r
      · rw [indicator_of_mem h, indicator_of_mem h, mul_one]
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    _ = _ := by
      rw [integral_indicator measurableSet_ball, Measure.restrict_restrict_of_subset hBall]

/-- A bounded nonnegative column with known mass on the cutoff core gives
the precise scaled L² datum needed for the second fitted Harnack step. -/
theorem ContinuousEndpointKernel.scaled_column_cutoff_data
    (k : ContinuousEndpointKernel Ω P Q) (y : Ω) (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (x : Space d) {r L C m : ℝ} (hr : 0 < r) (hL : 0 < L) (hrL : r ≤ L)
    (hSmall : ball x (2 * r) ⊆ Ω) (hC : 0 ≤ C)
    (hDiagonal : ∀ z : Ω, k.density (z, y) ≤ C / L ^ d)
    (hMass : m ≤ ∫ z in ball x r, k.column y z) :
    ∃ f : Lp ℝ 2 (volume.restrict Ω),
      (f : Space d → ℝ) =ᵐ[volume.restrict Ω] (fun z => r ^ d * k.column y z) ∧
      (0 ≤ᵐ[volume.restrict Ω] (f : Space d → ℝ)) ∧
      ‖f‖ ^ 2 ≤ C * r ^ d ∧
      m * r ^ d ≤ ⟪f, (energyTriple hd s hs hs₁ Ω hΩ).inclusion
        (dirichletBallCutoffTest hd s hs hs₁ Ω hΩ x r hr hSmall)⟫_ℝ := by
  classical
  let μ := (volume : Measure (Space d)).restrict Ω
  let g := k.column y
  have hg : MemLp g 2 μ := (k.column_data y).1
  let G := hg.toLp g
  let f := (r ^ d) • G
  have hCoeff : 0 ≤ r ^ d := pow_nonneg hr.le _
  have hg0 (z : Space d) : 0 ≤ g z := by
    by_cases hz : z ∈ Ω
    · exact (k.nonnegative (⟨z, hz⟩, y)).trans_eq (kernelSectionZero_of_mem (fun x : Ω =>
        k.density (x, y)) hz).symm
    · change 0 ≤ (if h : z ∈ Ω then k.density (⟨z, h⟩, y) else 0)
      rw [dite_eq_right hz]
  have hAE : (f : Space d → ℝ) =ᵐ[μ] fun z => r ^ d * g z := by
    filter_upwards [Lp.coeFn_smul (r ^ d) G, hg.coeFn_toLp] with z hsmul hG
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hG]
  have hf0 : 0 ≤ᵐ[μ] (f : Space d → ℝ) := by
    filter_upwards [hAE] with z hz
    change 0 ≤ f z
    rw [hz]
    exact mul_nonneg hCoeff (hg0 z)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  have hgInt : Integrable g μ := hg.integrable (by norm_num)
  have hg2Int : Integrable (fun z => g z * g z) μ := hg.integrable_mul hg
  have hGSq : ‖G‖ ^ 2 = ∫ z, g z * g z ∂μ := by
    rw [← real_inner_self_eq_norm_sq, l2_inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with z hz
    rw [hz]
  have hNormG : ‖G‖ ^ 2 ≤ C / L ^ d := by
    rw [hGSq]
    have h := integral_mono_ae hg2Int (hgInt.const_mul (C / L ^ d)) (f := fun z => g z * g z)
      (g := fun z => (C / L ^ d) * g z) (by
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
        have hgz : g z ≤ C / L ^ d := by
          simpa only [g, ContinuousEndpointKernel.column, kernelSectionZero_of_mem _ hz]
            using hDiagonal ⟨z, hz⟩
        exact mul_le_mul_of_nonneg_right hgz (hg0 z))
    rw [integral_const_mul] at h
    exact h.trans (mul_le_of_le_one_right (div_nonneg hC (pow_nonneg hL.le _))
      (k.column_data y).2.1)
  have hNorm : ‖f‖ ^ 2 ≤ C * r ^ d := by
    have hAbs : ‖(r ^ d : ℝ)‖ = r ^ d := Real.norm_of_nonneg hCoeff
    have hScale : r ^ d / L ^ d ≤ 1 := (div_le_one (pow_pos hL _)).mpr
      (pow_le_pow_left₀ hr.le hrL _)
    calc
      _ = (r ^ d) ^ 2 * ‖G‖ ^ 2 := by rw [show f = (r ^ d) • G from rfl, norm_smul, hAbs, mul_pow]
      _ ≤ (r ^ d) ^ 2 * (C / L ^ d) := mul_le_mul_of_nonneg_left hNormG (sq_nonneg _)
      _ = (C * r ^ d) * (r ^ d / L ^ d) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hC hCoeff) hScale
  refine ⟨f, hAE, hf0, hNorm, ?_⟩
  let v := dirichletBallCutoffTest hd s hs hs₁ Ω hΩ x r hr hSmall
  let η := ballCutoff x (2 * r) (by positivity)
  let tv := (energyTriple hd s hs hs₁ Ω hΩ).inclusion v
  have htv := dirichletBallCutoffTest_inclusion_ae_eq hd s hs hs₁ Ω hΩ x r hr hSmall
  have hProd : Integrable (fun z => r ^ d * g z * η z) μ := by
    refine (l2_integrable_mul f tv).congr ?_
    filter_upwards [hAE, htv] with z hz hv
    exact congrArg₂ (· * ·) hz hv
  have hBall : ball x r ⊆ Ω :=
    (ball_subset_ball (by linarith only [hr] : r ≤ 2 * r)).trans hSmall
  have hOnBall : ∀ z ∈ ball x r, η z = 1 := by
    intro z hz
    apply ballCutoff_one
    exact mem_closedBall.mpr (by have h := mem_ball.mp hz; linarith only [h])
  have hLower :
      (∫ z, (ball x r).indicator (fun z => r ^ d * g z) z ∂μ) ≤
        ∫ z, r ^ d * g z * η z ∂μ := by
    apply integral_mono_ae ((hgInt.const_mul (r ^ d)).indicator measurableSet_ball) hProd
    filter_upwards [] with z
    by_cases hz : z ∈ ball x r
    · rw [indicator_of_mem hz, hOnBall z hz, mul_one]
    · rw [indicator_of_notMem hz]
      exact mul_nonneg (mul_nonneg hCoeff (hg0 z)) (ballCutoff_mem_Icc x (2 * r) (by positivity)
        z).1
  rw [integral_indicator measurableSet_ball, Measure.restrict_restrict_of_subset hBall,
    integral_const_mul] at hLower
  calc
    m * r ^ d ≤ r ^ d * ∫ z in ball x r, g z := by
      rw [mul_comm m]
      exact mul_le_mul_of_nonneg_left hMass hCoeff
    _ ≤ ∫ z, r ^ d * g z * η z ∂μ := hLower
    _ = ⟪f, tv⟫_ℝ := by
      rw [l2_inner_eq_integral_mul]
      apply integral_congr_ae
      filter_upwards [hAE, htv] with z hz hv
      exact (congrArg₂ (· * ·) hz hv).symm

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
