/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletCauchyComparison
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletKernelPairingUpper
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The canonical Cauchy comparison on the literal indicator pairs. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- The whole-space L² class of a ball indicator. -/
def wholeSpaceBallIndicator {d : ℕ} (x : Space d) (r : ℝ) :
    Lp ℝ 2 (volume : Measure (Space d)) :=
  indicatorConstLp 2 (s := ball x r) measurableSet_ball measure_ball_lt_top.ne (1 : ℝ)

theorem wholeSpaceBallIndicator_ae_eq {d : ℕ} (x : Space d) (r : ℝ) :
    (wholeSpaceBallIndicator x r : Space d → ℝ) =ᵐ[volume]
      (ball x r).indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

/-- Positivity, mass and actual support for the whole-space ball datum. -/
theorem wholeSpaceBallIndicator_data {d : ℕ} (x : Space d) (r : ℝ) :
    let f := wholeSpaceBallIndicator x r
    Integrable (f : Space d → ℝ) volume ∧
    0 ≤ᵐ[volume] (f : Space d → ℝ) ∧
    (∀ᵐ z ∂volume, z ∉ ball x r → f z = 0) ∧
    (∫ z, f z) = (volume : Measure (Space d)).real (ball x r) := by
  intro f
  have h := wholeSpaceBallIndicator_ae_eq x r
  have hOne : IntegrableOn (fun _ : Space d => (1 : ℝ)) (ball x r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  refine ⟨((integrable_indicator_iff measurableSet_ball).2 hOne).congr h.symm, ?_, ?_, ?_⟩
  · filter_upwards [h] with z hz
    rw [hz]
    by_cases hx : z ∈ ball x r <;> simp [hx]
  · filter_upwards [h] with z hz hnot
    rw [hz, indicator_of_notMem hnot]
  · rw [integral_congr_ae h, integral_indicator measurableSet_ball, setIntegral_const,
      smul_eq_mul, mul_one]

/-- The zero extension of the restricted input ball is the exact same
whole-space ball loading as in the Cauchy endpoint pairing. -/
theorem dirichlet_ball_indicator_pairing_le_cauchy
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (x y : Space d) (r : ℝ) (hr : 0 < r)
    (hx : ball x r ⊆ Ω) (hy : ball y r ⊆ Ω) :
    let f := dirichletBallIndicatorLoading Ω y r hr
    let g := dirichletBallIndicatorLoading Ω x r hr
    let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab.le
    let U := evolution (wholeSpaceEnergyTriple hd s hs hs₁)
      (wholeSpaceKernelForm hd hs hs₁ hK hlower hupper) a b hab.le
    ⟪P f, g⟫_ℝ ≤ ⟪U (wholeSpaceBallIndicator y r), wholeSpaceBallIndicator x r⟫_ℝ := by
  intro f g P U
  let F := wholeSpaceBallIndicator y r
  let G := wholeSpaceBallIndicator x r
  let J := (ball y r).indicator (fun _ : Space d => (1 : ℝ))
  have hf0 : 0 ≤ᵐ[volume.restrict Ω] (f : Space d → ℝ) :=
    dirichletBallIndicatorLoading_nonneg Ω y r hr
  obtain ⟨f₀, hf₀, v, k, h₀, hZero, hRest, _, _, _, _, _, hEvo, hOrder⟩ :=
    dirichlet_canonical_cauchy_comparison_exists hd hs hs₁ hab Ω hΩ hBounded
      hK hlower hupper f hf0
  have hLocal : f₀ =ᵐ[volume.restrict Ω] J := by
    have hRestr := LpToLpRestrictCLM_coeFn ℝ Ω (hf₀.toLp f₀)
    have hEq := dirichletBallIndicatorLoading_ae_eq Ω y r hr
    rw [hRest] at hRestr
    have hRaw : (hf₀.toLp f₀ : Space d → ℝ) =ᵐ[volume.restrict Ω] f₀ :=
      ae_restrict_of_ae hf₀.coeFn_toLp
    calc
      f₀ =ᵐ[volume.restrict Ω] (hf₀.toLp f₀ : Space d → ℝ) := hRaw.symm
      _ =ᵐ[volume.restrict Ω] (f : Space d → ℝ) := hRestr.symm
      _ =ᵐ[volume.restrict Ω] J := hEq
  have hGlobal : f₀ =ᵐ[volume] J := by
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hLocal,
      (ae_restrict_iff' hΩ.measurableSet.compl).mp hZero] with z hIn hOut
    by_cases hz : z ∈ Ω
    · exact hIn hz
    · have hBall : z ∉ ball y r := fun hw => hz (hy hw)
      have hEq := hOut hz
      simpa only [J, indicator_of_notMem hBall, Pi.zero_apply] using hEq
  have hInput : hf₀.toLp f₀ = F := by
    apply Lp.ext
    exact hf₀.coeFn_toLp.trans (hGlobal.trans (wholeSpaceBallIndicator_ae_eq y r).symm)
  have hEnd : (P f : Space d → ℝ) ≤ᵐ[volume.restrict Ω] (U F : Space d → ℝ) := by
    have hCmp := hOrder b ⟨hab.le, le_rfl⟩
    rw [hEvo b ⟨hab.le, le_rfl⟩, hInput] at hCmp
    exact hCmp
  have hInd₀ : ⟪P f, g⟫_ℝ = ∫ z in ball x r, P f z := by
    rw [L2.inner_def]
    calc
      _ = ∫ z in Ω, P f z * g z := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          change ⟪P f z, g z⟫_ℝ = P f z * g z
          rw [Real.inner_apply, mul_comm]
      _ = _ := integral_mul_dirichletBallIndicatorLoading Ω x r hr hx (P f)
  have hInd₁ : ⟪U F, G⟫_ℝ = ∫ z in ball x r, U F z := by
    rw [L2.inner_def, ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [wholeSpaceBallIndicator_ae_eq x r] with z hz
    change ⟪U F z, G z⟫_ℝ = (ball x r).indicator (fun w => U F w) z
    rw [Real.inner_apply]
    rw [hz]
    by_cases hmem : z ∈ ball x r <;> simp [hmem, mul_comm]
  rw [hInd₀, hInd₁]
  let : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact integral_mono_ae
    ((Lp.memLp (P f)).mono_measure (Measure.restrict_mono_set _ hx)
      |>.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    ((Lp.memLp (U F)).mono_measure Measure.restrict_le_self
      |>.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    (ae_restrict_of_ae_restrict_of_subset hx hEnd)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
