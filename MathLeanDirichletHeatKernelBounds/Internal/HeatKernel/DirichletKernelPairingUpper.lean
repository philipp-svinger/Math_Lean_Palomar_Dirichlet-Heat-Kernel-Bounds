/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletInitialCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! Continuous endpoint densities are determined by bounds on their local indicator tests. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

theorem integral_mul_dirichletBallIndicatorLoading {d : ℕ} (Ω : Set (Space d))
    (x : Space d) (r : ℝ) (hr : 0 < r) (hB : ball x r ⊆ Ω) (v : Space d → ℝ) :
    (∫ z in Ω, v z * dirichletBallIndicatorLoading Ω x r hr z) =
      ∫ z in ball x r, v z := by
  let μ : Measure (Space d) := volume
  let B := ball x r
  have hInd := dirichletBallIndicatorLoading_ae_eq Ω x r hr
  calc
    _ = ∫ z, B.indicator v z ∂μ.restrict Ω := by
      apply integral_congr_ae
      filter_upwards [hInd] with z hz
      rw [hz]
      by_cases hzB : z ∈ B
      · rw [indicator_of_mem hzB, indicator_of_mem hzB, mul_one]
      · rw [indicator_of_notMem hzB, indicator_of_notMem hzB, mul_zero]
    _ = ∫ z, v z ∂(μ.restrict Ω).restrict B := integral_indicator measurableSet_ball
    _ = _ := by rw [Measure.restrict_restrict_of_subset hB]

/-- A local estimate on actual bilinear indicator pairings bounds the
pointwise continuous kernel. It suffices to test arbitrarily small
balls with the same radius about the two given points. -/
theorem ContinuousEndpointKernel.density_le_of_indicator_pairings
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    {P Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
    (k : ContinuousEndpointKernel Ω P Q) (x y : Ω) {R c : ℝ} (hR : 0 < R)
    (hPair : ∀ r : ℝ, ∀ hr : 0 < r, r ≤ R →
      ball x.val r ⊆ Ω → ball y.val r ⊆ Ω →
      let f := dirichletBallIndicatorLoading Ω y.val r hr
      let g := dirichletBallIndicatorLoading Ω x.val r hr
      ⟪P f, g⟫_ℝ ≤ c * (volume : Measure (Space d)).real (ball y.val r) *
        (volume : Measure (Space d)).real (ball x.val r)) :
    k.density (x, y) ≤ c := by
  by_contra! hBad
  let M := (c + k.density (x, y)) / 2
  have hcM : c < M := by dsimp only [M]; linarith only [hBad]
  have hxyM : M < k.density (x, y) := by dsimp only [M]; linarith only [hBad]
  have hOpen : IsOpen (k.density ⁻¹' Ioi M) :=
    k.continuous_density.isOpen_preimage _ isOpen_Ioi
  obtain ⟨rK, hrK, hKBall⟩ := Metric.isOpen_iff.mp hOpen (x, y) hxyM
  obtain ⟨rx, hrx, hxBall⟩ := Metric.isOpen_iff.mp hΩ x.val x.property
  obtain ⟨ry, hry, hyBall⟩ := Metric.isOpen_iff.mp hΩ y.val y.property
  let r := min R (min rK (min rx ry))
  have hr : 0 < r := lt_min hR (lt_min hrK (lt_min hrx hry))
  have hrR : r ≤ R := min_le_left _ _
  have hrK' : r ≤ rK := (min_le_right _ _).trans (min_le_left _ _)
  have hrx' : r ≤ rx :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hry' : r ≤ ry :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let X := ball x.val r
  let Y := ball y.val r
  have hX : X ⊆ Ω := (ball_subset_ball hrx').trans hxBall
  have hY : Y ⊆ Ω := (ball_subset_ball hry').trans hyBall
  let μ : Measure (Space d) := volume
  let Vx := μ.real X
  let Vy := μ.real Y
  have hVx : 0 < Vx := ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne'
    measure_ball_lt_top.ne
  have hVy : 0 < Vy := ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne'
    measure_ball_lt_top.ne
  let f := dirichletBallIndicatorLoading Ω y.val r hr
  let g := dirichletBallIndicatorLoading Ω x.val r hr
  have hDensity (z w : Space d) (hz : z ∈ X) (hw : w ∈ Y) :
      M ≤ k.density ((⟨z, hX hz⟩ : Ω), (⟨w, hY hw⟩ : Ω)) := by
    apply le_of_lt
    apply hKBall
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hz).trans_le hrK', (mem_ball.mp hw).trans_le hrK'⟩
  have hRow (z : Space d) (hz : z ∈ X) :
      M * Vy ≤ k.forward ⟨z, hX hz⟩ f := by
    let v := k.row ⟨z, hX hz⟩
    have hMem : MemLp v 2 (μ.restrict Y) :=
      ((k.row_data ⟨z, hX hz⟩).1).mono_measure (Measure.restrict_mono_set _ hY)
    have : IsFiniteMeasure (μ.restrict Y) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hInt : IntegrableOn v Y μ :=
      memLp_one_iff_integrable.mp (hMem.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have hConst : IntegrableOn (fun _ : Space d => M) Y μ :=
      integrableOn_const measure_ball_lt_top.ne
    have hPoint : ∀ w ∈ Y, M ≤ v w := by
      intro w hw
      change M ≤ kernelSectionZero (fun q : Ω => k.density (⟨z, hX hz⟩, q)) w
      exact (hDensity z w hz hw).trans_eq (kernelSectionZero_of_mem (fun q : Ω =>
        k.density (⟨z, hX hz⟩, q)) (hY hw)).symm
    calc
      M * Vy = ∫ w in Y, M ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in Y, v w ∂μ := setIntegral_mono_on hConst hInt measurableSet_ball hPoint
      _ = ∫ w in Ω, v w * f w ∂μ :=
        (integral_mul_dirichletBallIndicatorLoading Ω y.val r hr hY v).symm
      _ = k.forward ⟨z, hX hz⟩ f := ((k.row_data ⟨z, hX hz⟩).2.2 f).2.symm
  have hOutput : ∀ᵐ z ∂μ.restrict X, M * Vy ≤ (P f) z := by
    have hF := ae_restrict_of_ae_restrict_of_subset hX (k.forward_ae f)
    filter_upwards [hF, ae_restrict_mem (measurableSet_ball (x := x.val) (ε := r))]
      with z hEq hz
    exact (hRow z hz).trans_eq (hEq (hX hz))
  have hMemX : MemLp (P f : Space d → ℝ) 2 (μ.restrict X) :=
    (Lp.memLp (P f)).mono_measure (Measure.restrict_mono_set _ hX)
  have : IsFiniteMeasure (μ.restrict X) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hIntX : Integrable (P f : Space d → ℝ) (μ.restrict X) :=
    memLp_one_iff_integrable.mp (hMemX.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hUpper := hPair r hr hrR hX hY
  have hLower : M * Vy * Vx ≤ ⟪P f, g⟫_ℝ := by
    rw [l2_inner_eq_integral_mul (P f) g,
      integral_mul_dirichletBallIndicatorLoading Ω x.val r hr hX (P f : Space d → ℝ)]
    calc
      _ = ∫ z in X, M * Vy ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono_ae (integrable_const (M * Vy)) hIntX hOutput
  have hLt : c * Vy * Vx < M * Vy * Vx :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcM hVy) hVx
  exact (not_le_of_gt hLt) (hLower.trans hUpper)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
