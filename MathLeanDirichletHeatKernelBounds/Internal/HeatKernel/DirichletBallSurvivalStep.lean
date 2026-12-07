/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughBallSurvivalStep
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenEvaluations

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletFittedCutoffStep
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! An indicator datum reproduces a fixed fraction of itself in one fitted step. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- The structural positive constant is fixed before the boundary and kernel
Hölder exponents; the original domain-specific conclusion is uniform in them. -/
theorem dirichlet_fitted_ball_indicator_survival_step_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s)
        (_hσ : 0 < σ) (_hσs : σ < s),
      ∀ (a b R : ℝ) (hR : 0 < R) (hDuration : b = a + (3 / 2) * R ^ (2 * s)),
        let r := R / 8
        ∀ (_ha : 0 ≤ a) (_hb : b ≤ 1) (a₀ b₀ : ℝ),
          b ≤ a₀ + b₀ → a₀ + b₀ - a ≤ 1 →
          ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
            (hBounded : Bornology.IsBounded Ω),
          IsOpen Ω' → Ω ⊆ Ω' →
          ∀ (x : Space d), ball x (16 * R / 7) ⊆ Ω →
          ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
          IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
          let f := dirichletBallIndicatorLoading Ω x r (by positivity)
          let hTime : a ≤ b := hDuration.symm ▸ le_of_lt (lt_add_of_pos_right a
            (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _)))
          ∀ᵐ y ∂volume.restrict Ω,
            c * f y ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
              hK hlower hupper a b hTime f y ∧
            c * f y ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
              (IsEllipticKernel.reverse hK a₀ b₀) hlower hupper a b hTime f y := by
  obtain ⟨c, hc, hStep⟩ := dirichlet_rough_fitted_ball_indicator_survival_step_exists hd hs hs₁
    hds hlower hupper
  refine ⟨c, hc, ?_⟩
  intro α σ hα hαs hσ hσs a b R hR hDuration r ha hb a₀ b₀ hRevLower hRevUpper Ω Ω' hΩ hBounded
    hΩ' hSub x hFit K hK hKH
  have ev := bounded_open_dirichlet_evaluations_exist hd hs hs₁ hds hlower hupper Ω hΩ.1 hBounded
  exact hStep a b R hR hDuration ha hb a₀ b₀ hRevLower hRevUpper Ω hΩ.1 hBounded ev x hFit K hK

/-- The same ball indicator survives one fitted step for the original and
reflected Dirichlet operators, with a structural positive constant. -/
theorem dirichlet_fitted_ball_indicator_survival_step_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a b R : ℝ) (hR : 0 < R) (hDuration : b = a + (3 / 2) * R ^ (2 * s)),
        let r := R / 8
        ∀ (_ha : 0 ≤ a) (_hb : b ≤ 1) (a₀ b₀ : ℝ),
          b ≤ a₀ + b₀ → a₀ + b₀ - a ≤ 1 →
          ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
            (hBounded : Bornology.IsBounded Ω),
          IsOpen Ω' → Ω ⊆ Ω' →
          ∀ (x : Space d), ball x (16 * R / 7) ⊆ Ω →
          ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
          IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
          let f := dirichletBallIndicatorLoading Ω x r (by positivity)
          let hTime : a ≤ b := hDuration.symm ▸ le_of_lt (lt_add_of_pos_right a
            (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _)))
          ∀ᵐ y ∂volume.restrict Ω,
            c * f y ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
              hK hlower hupper a b hTime f y ∧
            c * f y ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
              (IsEllipticKernel.reverse hK a₀ b₀) hlower hupper a b hTime f y := by
  obtain ⟨c, hc, hUniform⟩ :=
    dirichlet_fitted_ball_indicator_survival_step_uniform_exists hd hs hs₁ hds hlower hupper
  exact ⟨c, hc, hUniform α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
