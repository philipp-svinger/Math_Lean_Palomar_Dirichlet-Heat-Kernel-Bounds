/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughFittedCutoffStep
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionPositivity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Fitted ball-indicator survival for the original and reflected Dirichlet flows. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- The actual ball indicator survives a fitted step for both Dirichlet
operators on a bounded open domain, with a structural positive constant. -/
theorem dirichlet_rough_fitted_ball_indicator_survival_step_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a b R : ℝ) (hR : 0 < R) (hDuration : b = a + (3 / 2) * R ^ (2 * s)),
        let r := R / 8
        ∀ (_ha : 0 ≤ a) (_hb : b ≤ 1) (a₀ b₀ : ℝ)
          (_hRevLower : b ≤ a₀ + b₀) (_hRevUpper : a₀ + b₀ - a ≤ 1),
          ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
            (_hEvaluations :
              has_dirichlet_evolution_evaluations hd hs hs₁ hlower hupper Ω hΩ hBounded),
          ∀ (x : Space d), ball x (16 * R / 7) ⊆ Ω →
          ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
          let f := dirichletBallIndicatorLoading Ω x r (by positivity)
          let hTime : a ≤ b := hDuration.symm ▸ le_of_lt (lt_add_of_pos_right a
            (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _)))
          ∀ᵐ y ∂volume.restrict Ω,
            c * f y ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
              hK hlower hupper a b hTime f y ∧
            c * f y ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
              (IsEllipticKernel.reverse hK a₀ b₀) hlower hupper a b hTime f y := by
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  obtain ⟨c, hc, hStep⟩ := dirichlet_rough_fitted_cutoff_survival_step_exists
    hd hs hs₁ hds hlower hupper hV hV.le
  refine ⟨c, hc, ?_⟩
  intro a b R hR hDuration r ha hb a₀ b₀ hRevLower hRevUpper Ω hΩ hBounded hEvaluations
    x hFit K hK f hTime
  subst b
  have hr : 0 < r := by dsimp only [r]; positivity
  let b := a + (3 / 2) * R ^ (2 * s)
  have hab : a < b := lt_add_of_pos_right a
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _))
  have hSmall : ball x (2 * r) ⊆ Ω :=
    (ball_subset_ball (by dsimp only [r]; linarith only [hR])).trans hFit
  have hBall : ball x r ⊆ Ω :=
    (ball_subset_ball (by linarith only [hr] : r ≤ 2 * r)).trans hSmall
  have hCore : ball x r ⊆ ball x (3 * R / 8) :=
    ball_subset_ball (by dsimp only [r]; linarith only [hR])
  have hf : 0 ≤ᵐ[volume.restrict Ω] (f : Space d → ℝ) :=
    dirichletBallIndicatorLoading_nonneg Ω x r hr
  have hNorm : ‖f‖ ^ 2 ≤ V * r ^ d := by
    have hN := dirichletBallIndicatorLoading_norm_sq Ω x r hr hBall
    change ‖f‖ ^ 2 = (volume : Measure (Space d)).real (ball x r) at hN
    rw [hN, ball_volume_real_eq_radius_pow hd x hr, mul_comm]
  have hMom := dirichletBallCutoffTest_initial_moment hd s hs hs₁ Ω hΩ x r hr hSmall
  have hMom' : V * r ^ d ≤ ⟪f, (energyTriple hd s hs hs₁ Ω hΩ).inclusion
      (dirichletBallCutoffTest hd s hs hs₁ Ω hΩ x r hr hSmall)⟫_ℝ := by
    rw [hMom]
    change V * r ^ d ≤ (volume : Measure (Space d)).real (ball x r)
    rw [ball_volume_real_eq_radius_pow hd x hr, mul_comm]
  have h := hStep a R hR ha hb a₀ b₀ hRevLower hRevUpper Ω hΩ hBounded hEvaluations
    x hFit hSmall K hK f hf hNorm hMom'
  have hF := dirichlet_evolution_nonnegative hd hs hs₁ hab Ω hΩ hBounded
    hK hlower hupper f hf b ⟨hab.le, le_rfl⟩
  have hD := dirichlet_evolution_nonnegative hd hs hs₁ hab Ω hΩ hBounded
    (IsEllipticKernel.reverse hK a₀ b₀) hlower hupper f hf b ⟨hab.le, le_rfl⟩
  filter_upwards [h, hF, hD, dirichletBallIndicatorLoading_ae_eq Ω x r hr]
    with y hy hyF hyD hyInd
  change f y = _ at hyInd
  rw [hyInd]
  by_cases hyBall : y ∈ ball x r
  · rw [indicator_of_mem hyBall, mul_one]
    exact hy (hCore hyBall)
  · rw [indicator_of_notMem hyBall, mul_zero]
    exact ⟨hyF, hyD⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
