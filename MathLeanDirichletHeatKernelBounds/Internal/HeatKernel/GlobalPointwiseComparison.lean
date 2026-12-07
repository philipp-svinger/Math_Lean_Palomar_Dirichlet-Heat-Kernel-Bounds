/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceDensityPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalDensity

/-! Pointwise domination of the Dirichlet kernel by the whole-space density
for the same coefficients and physical time interval. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- The actual full-space evolution between the stated physical endpoints. -/
noncomputable def wholeSpaceEndpointEvolution
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (η τ : ℝ) (hητ : η ≤ τ) :
    Lp ℝ 2 (volume : Measure (Space d)) →
      Lp ℝ 2 (volume : Measure (Space d)) :=
  evolution (wholeSpaceEnergyTriple hd s hs hs₁)
    (wholeSpaceKernelForm hd hs hs₁ hK hlower hupper) η τ hητ

/-- A continuous L² density represents one fixed whole-space endpoint operator
on every L² datum.  The row L² condition makes every displayed pairing
integrable. -/
structure ContinuousL2OperatorDensity {d : ℕ}
    (U : Lp ℝ 2 (volume : Measure (Space d)) →
      Lp ℝ 2 (volume : Measure (Space d))) where
  density : Space d × Space d → ℝ
  continuous_density : Continuous density
  nonnegative : ∀ x y, 0 ≤ density (x, y)
  row_memLp : ∀ x, MemLp (fun y => density (x, y)) 2 volume
  represents : ∀ f : Lp ℝ 2 (volume : Measure (Space d)),
    ∀ᵐ x ∂volume,
      (U f : Space d → ℝ) x = ∫ y, density (x, y) * f y

namespace ContinuousEndpointKernel

/-- If actual endpoint pairings against equal-radius ball indicators are
dominated by a whole-space operator represented by a continuous L² density,
then the Dirichlet density is pointwise bounded by that density.

This is an identification lemma only: `U` and its representation are given,
and the comparison premise concerns L² operator pairings, not an assumed
pointwise kernel inequality. -/
theorem density_le_of_pairing_domination_by_continuous_density
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    {P Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ]
      Lp ℝ 2 (volume.restrict Ω)}
    (k : ContinuousEndpointKernel Ω P Q)
    (U : Lp ℝ 2 (volume : Measure (Space d)) →
      Lp ℝ 2 (volume : Measure (Space d)))
    (q : Space d × Space d → ℝ)
    (hq : Continuous q)
    (hqRow : ∀ x, MemLp (fun y => q (x, y)) 2 volume)
    (hRep : ∀ f : Lp ℝ 2 (volume : Measure (Space d)),
      ∀ᵐ x ∂volume,
        (U f : Space d → ℝ) x = ∫ y, q (x, y) * f y)
    (x y : Ω)
    (hPair : ∀ r : ℝ, ∀ hr : 0 < r,
      ball x.val r ⊆ Ω → ball y.val r ⊆ Ω →
        ⟪P (dirichletBallIndicatorLoading Ω y.val r hr),
          (dirichletBallIndicatorLoading Ω x.val r hr)⟫_ℝ ≤
        ⟪U (wholeSpaceBallIndicator y.val r),
          (wholeSpaceBallIndicator x.val r)⟫_ℝ) :
    k.density (x, y) ≤ q (x.val, y.val) := by
  by_contra! hBad
  let M := (q (x.val, y.val) + k.density (x, y)) / 2
  let N := (q (x.val, y.val) + M) / 2
  have hqM : q (x.val, y.val) < M := by
    dsimp only [M]
    linarith only [hBad]
  have hNM : N < M := by
    dsimp only [N]
    linarith only [hqM]
  have hqN : q (x.val, y.val) < N := by
    dsimp only [N]
    linarith only [hqM]
  have hMk : M < k.density (x, y) := by
    dsimp only [M]
    linarith only [hBad]
  have hKOpen : IsOpen (k.density ⁻¹' Ioi M) :=
    k.continuous_density.isOpen_preimage _ isOpen_Ioi
  have hQOpen : IsOpen (q ⁻¹' Iio N) :=
    hq.isOpen_preimage _ isOpen_Iio
  obtain ⟨rK, hrK, hKBall⟩ := Metric.isOpen_iff.mp hKOpen (x, y) hMk
  obtain ⟨rQ, hrQ, hQBall⟩ := Metric.isOpen_iff.mp hQOpen
    (x.val, y.val) hqN
  obtain ⟨rx, hrx, hxBall⟩ := Metric.isOpen_iff.mp hΩ x.val x.property
  obtain ⟨ry, hry, hyBall⟩ := Metric.isOpen_iff.mp hΩ y.val y.property
  let r := min rK (min rQ (min rx ry))
  have hr : 0 < r := lt_min hrK (lt_min hrQ (lt_min hrx hry))
  have hrK' : r ≤ rK := min_le_left _ _
  have hrQ' : r ≤ rQ := (min_le_right _ _).trans (min_le_left _ _)
  have hrx' : r ≤ rx :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hry' : r ≤ ry :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let X := ball x.val r
  let Y := ball y.val r
  have hX : X ⊆ Ω := (ball_subset_ball hrx').trans hxBall
  have hY : Y ⊆ Ω := (ball_subset_ball hry').trans hyBall
  have hDensity (z w : Space d) (hz : z ∈ X) (hw : w ∈ Y) :
      M < k.density ((⟨z, hX hz⟩ : Ω), (⟨w, hY hw⟩ : Ω)) := by
    apply hKBall
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hz).trans_le hrK',
      (mem_ball.mp hw).trans_le hrK'⟩
  have hQDensity (z w : Space d) (hz : z ∈ X) (hw : w ∈ Y) :
      q (z, w) < N := by
    apply hQBall
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hz).trans_le hrQ',
      (mem_ball.mp hw).trans_le hrQ'⟩
  let μ : Measure (Space d) := volume
  let Vx := μ.real X
  let Vy := μ.real Y
  have hVx : 0 < Vx :=
    ENNReal.toReal_pos (measure_ball_pos μ x.val hr).ne' measure_ball_lt_top.ne
  have hVy : 0 < Vy :=
    ENNReal.toReal_pos (measure_ball_pos μ y.val hr).ne' measure_ball_lt_top.ne
  let f := dirichletBallIndicatorLoading Ω y.val r hr
  let g := dirichletBallIndicatorLoading Ω x.val r hr
  let F := wholeSpaceBallIndicator y.val r
  let G := wholeSpaceBallIndicator x.val r
  have hRow (z : Space d) (hz : z ∈ X) :
      M * Vy ≤ k.forward ⟨z, hX hz⟩ f := by
    let v := k.row ⟨z, hX hz⟩
    have hMem : MemLp v 2 (μ.restrict Y) :=
      ((k.row_data ⟨z, hX hz⟩).1).mono_measure
        (Measure.restrict_mono_set _ hY)
    let : IsFiniteMeasure (μ.restrict Y) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hInt : IntegrableOn v Y μ :=
      memLp_one_iff_integrable.mp (hMem.mono_exponent
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have hConst : IntegrableOn (fun _ : Space d => M) Y μ :=
      integrableOn_const measure_ball_lt_top.ne
    have hPoint : ∀ w ∈ Y, M ≤ v w := by
      intro w hw
      change M ≤ kernelSectionZero
        (fun q : Ω => k.density (⟨z, hX hz⟩, q)) w
      exact (le_of_lt (hDensity z w hz hw)).trans_eq
        (kernelSectionZero_of_mem
          (fun q : Ω => k.density (⟨z, hX hz⟩, q)) (hY hw)).symm
    calc
      M * Vy = ∫ w in Y, M ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ,
          smul_eq_mul, mul_comm]
      _ ≤ ∫ w in Y, v w ∂μ :=
        setIntegral_mono_on hConst hInt measurableSet_ball hPoint
      _ = ∫ w in Ω, v w * f w ∂μ :=
        (integral_mul_dirichletBallIndicatorLoading Ω y.val r hr hY v).symm
      _ = k.forward ⟨z, hX hz⟩ f := ((k.row_data ⟨z, hX hz⟩).2.2 f).2.symm
  have hOutput : ∀ᵐ z ∂μ.restrict X, M * Vy ≤ (P f) z := by
    have hF := ae_restrict_of_ae_restrict_of_subset hX (k.forward_ae f)
    filter_upwards [hF,
      ae_restrict_mem (measurableSet_ball (x := x.val) (ε := r))]
      with z hEq hz
    exact (hRow z hz).trans_eq (hEq (hX hz))
  have hMemX : MemLp (P f : Space d → ℝ) 2 (μ.restrict X) :=
    (Lp.memLp (P f)).mono_measure (Measure.restrict_mono_set _ hX)
  let : IsFiniteMeasure (μ.restrict X) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hIntX : Integrable (P f : Space d → ℝ) (μ.restrict X) :=
    memLp_one_iff_integrable.mp (hMemX.mono_exponent
      (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hDirichletLower : M * Vy * Vx ≤ ⟪P f, g⟫_ℝ := by
    rw [l2_inner_eq_integral_mul (P f) g,
      integral_mul_dirichletBallIndicatorLoading Ω x.val r hr hX
        (P f : Space d → ℝ)]
    calc
      M * Vy * Vx = ∫ z in X, M * Vy ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ,
          smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono_ae (integrable_const (M * Vy)) hIntX hOutput
  have hGlobalPairing : ⟪U F, G⟫_ℝ = ∫ z in X, (U F : Space d → ℝ) z :=
    wholeSpace_inner_ballIndicator_eq_integral _ x.val r
  have hRepBall (z : Space d) :
      (∫ w, q (z, w) * F w) = ∫ w in Y, q (z, w) :=
    integral_mul_wholeSpaceBallIndicator _ _ _
  have hGlobalOutput :
      ∀ᵐ z ∂μ.restrict X, (U F : Space d → ℝ) z ≤ N * Vy := by
    have hRepX := ae_restrict_of_ae (s := X) (hRep F)
    filter_upwards [hRepX,
      ae_restrict_mem (measurableSet_ball (x := x.val) (ε := r))]
      with z hzRep hz
    rw [hzRep, hRepBall]
    let : IsFiniteMeasure (μ.restrict Y) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hQMem : MemLp (fun w => q (z, w)) 2 (μ.restrict Y) :=
      (hqRow z).mono_measure Measure.restrict_le_self
    have hQInt : IntegrableOn (fun w => q (z, w)) Y μ :=
      memLp_one_iff_integrable.mp (hQMem.mono_exponent
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have hConst : IntegrableOn (fun _ : Space d => N) Y μ :=
      integrableOn_const measure_ball_lt_top.ne
    have hPoint : ∀ w ∈ Y, q (z, w) ≤ N := by
      intro w hw
      exact (hQDensity z w hz hw).le
    calc
      _ ≤ ∫ w in Y, N ∂μ :=
        setIntegral_mono_on hQInt hConst measurableSet_ball hPoint
      _ = N * Vy := by
        rw [integral_const, measureReal_restrict_apply_univ,
          smul_eq_mul, mul_comm]
  have hMemGlobalX : MemLp (U F : Space d → ℝ) 2 (μ.restrict X) :=
    (Lp.memLp (U F)).mono_measure (Measure.restrict_le_self)
  have hIntGlobalX : Integrable (U F : Space d → ℝ) (μ.restrict X) :=
    memLp_one_iff_integrable.mp (hMemGlobalX.mono_exponent
      (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hGlobalUpper : ⟪U F, G⟫_ℝ ≤ N * Vy * Vx := by
    rw [hGlobalPairing]
    calc
      _ ≤ ∫ z in X, N * Vy ∂μ :=
        integral_mono_ae hIntGlobalX (integrable_const (N * Vy)) hGlobalOutput
      _ = N * Vy * Vx := by
        rw [integral_const, measureReal_restrict_apply_univ,
          smul_eq_mul, mul_comm]
  have hPairAtR := hPair r hr hX hY
  have hContradiction :=
    hDirichletLower.trans (hPairAtR.trans hGlobalUpper)
  have hStrict : N * Vy * Vx < M * Vy * Vx :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hNM hVy) hVx
  exact (not_le_of_gt hStrict) hContradiction

end ContinuousEndpointKernel

/-- The pointwise Dirichlet comparison for one actual physical interval.
The independent density must represent the actual whole-space evolution
from `η` to `τ`; no elapsed-time/physical-time identification is assumed. -/
theorem dirichlet_endpoint_density_le_wholeSpace_evolution_density
    {d : ℕ} (hd : 0 < d) {s lower upper η τ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hητ : η < τ)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
    (k : ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper η τ hητ.le) Q)
    (ρ : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper η τ hητ.le))
    (x y : Ω) :
    k.density (x, y) ≤ ρ.density (x.val, y.val) := by
  apply ContinuousEndpointKernel.density_le_of_pairing_domination_by_continuous_density
    hΩ k (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper η τ hητ.le)
    ρ.density ρ.continuous_density ρ.row_memLp ρ.represents x y
  intro r hr hX hY
  simpa [wholeSpaceEndpointEvolution] using
    (dirichlet_ball_indicator_pairing_le_cauchy hd hs hs₁ hητ Ω hΩ hBounded
      hK hlower hupper x.val y.val r hr hX hY)

/-- The comparison also holds for the ambient zero extension in both spatial
coordinates.  Outside the domain it uses only nonnegativity of the given
whole-space density. -/
theorem dirichlet_ambientDensity_le_wholeSpace_evolution_density
    {d : ℕ} (hd : 0 < d) {s lower upper η τ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hητ : η < τ)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
    (k : ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper η τ hητ.le) Q)
    (ρ : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper η τ hητ.le))
    (x y : Space d) :
    k.ambientDensity x y ≤ ρ.density (x, y) := by
  by_cases hx : x ∈ Ω
  · by_cases hy : y ∈ Ω
    · rw [k.ambientDensity_of_mem hx hy]
      exact dirichlet_endpoint_density_le_wholeSpace_evolution_density
        hd hs hs₁ hητ Ω hΩ hBounded hK hlower hupper k ρ
        ⟨x, hx⟩ ⟨y, hy⟩
    · rw [k.ambientDensity_eq_zero (Or.inr hy)]
      exact ρ.nonnegative x y
  · rw [k.ambientDensity_eq_zero (Or.inl hx)]
    exact ρ.nonnegative x y

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
