/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughFittedCutoffStep
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenEvaluations

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletCutoffSurvivalStep
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletFittedKernelCharts
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletClosedEvolutionFamily
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling

/-! Fitted one-step lower bounds for both original and reflected kernels. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

-- Both selected chart families are elaborated against their exact endpoint operators.
/-- The structural positive constant is fixed before the boundary and kernel
Hölder exponents; the original domain-specific conclusion is uniform in them. -/
theorem dirichlet_fitted_cutoff_survival_step_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper m M : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (α σ : ℝ) (hα : 0 < α) (hαs : α < s)
        (hσ : 0 < σ) (hσs : σ < s),
      ∀ (a R : ℝ) (hR : 0 < R),
        let b := a + (3 / 2) * R ^ (2 * s)
        let r := R / 8
        ∀ (ha : 0 ≤ a) (hb : b ≤ 1) (a₀ b₀ : ℝ),
          b ≤ a₀ + b₀ → a₀ + b₀ - a ≤ 1 →
          ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
            (hBounded : Bornology.IsBounded Ω),
          IsOpen Ω' → Ω ⊆ Ω' →
          ∀ (x : Space d) (hFit : ball x (16 * R / 7) ⊆ Ω)
            (hSmall : ball x (2 * r) ⊆ Ω)
            (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
          IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
          let μ := (volume : Measure (Space d)).restrict Ω
          let H := Lp ℝ 2 μ
          let T := energyTriple hd s hs hs₁ Ω hΩ.1
          let v := dirichletBallCutoffTest hd s hs hs₁ Ω hΩ.1 x r (by positivity) hSmall
          let hTime : a ≤ b := le_of_lt (lt_add_of_pos_right a
            (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _)))
          ∀ (f : H), 0 ≤ᵐ[μ] (f : Space d → ℝ) →
            ‖f‖ ^ 2 ≤ M * r ^ d → m * r ^ d ≤ ⟪f, T.inclusion v⟫_ℝ →
            ∀ᵐ y ∂μ, y ∈ ball x (3 * R / 8) →
              c ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
                hK hlower hupper a b hTime f y ∧
              c ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
                (IsEllipticKernel.reverse hK a₀ b₀) hlower hupper a b hTime f y := by
  obtain ⟨c, hc, hStep⟩ := dirichlet_rough_fitted_cutoff_survival_step_exists hd hs hs₁ hds hlower
    hupper hm hM
  refine ⟨c, hc, ?_⟩
  intro α σ hα hαs hσ hσs a R hR b r ha hb a₀ b₀ hRevLower hRevUpper Ω Ω' hΩ hBounded hΩ' hSub x
    hFit hSmall K hK hKH
  have ev := bounded_open_dirichlet_evaluations_exist hd hs hs₁ hds hlower hupper Ω hΩ.1 hBounded
  exact hStep a R hR ha hb a₀ b₀ hRevLower hRevUpper Ω hΩ.1 hBounded ev x hFit hSmall K hK

/-- The same cutoff data imply one pointwise lower step for the original
kernel and for a fixed reflection on any fitted subinterval. -/
theorem dirichlet_fitted_cutoff_survival_step_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper m M : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a R : ℝ) (hR : 0 < R),
        let b := a + (3 / 2) * R ^ (2 * s)
        let r := R / 8
        ∀ (ha : 0 ≤ a) (hb : b ≤ 1) (a₀ b₀ : ℝ),
          b ≤ a₀ + b₀ → a₀ + b₀ - a ≤ 1 →
          ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
            (hBounded : Bornology.IsBounded Ω),
          IsOpen Ω' → Ω ⊆ Ω' →
          ∀ (x : Space d) (hFit : ball x (16 * R / 7) ⊆ Ω)
            (hSmall : ball x (2 * r) ⊆ Ω)
            (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
          IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
          let μ := (volume : Measure (Space d)).restrict Ω
          let H := Lp ℝ 2 μ
          let T := energyTriple hd s hs hs₁ Ω hΩ.1
          let v := dirichletBallCutoffTest hd s hs hs₁ Ω hΩ.1 x r (by positivity) hSmall
          let hTime : a ≤ b := le_of_lt (lt_add_of_pos_right a
            (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _)))
          ∀ (f : H), 0 ≤ᵐ[μ] (f : Space d → ℝ) →
            ‖f‖ ^ 2 ≤ M * r ^ d → m * r ^ d ≤ ⟪f, T.inclusion v⟫_ℝ →
            ∀ᵐ y ∂μ, y ∈ ball x (3 * R / 8) →
              c ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
                hK hlower hupper a b hTime f y ∧
              c ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
                (IsEllipticKernel.reverse hK a₀ b₀) hlower hupper a b hTime f y := by
  obtain ⟨c, hc, hUniform⟩ :=
    dirichlet_fitted_cutoff_survival_step_uniform_exists hd hs hs₁ hds hlower hupper hm hM
  exact ⟨c, hc, hUniform α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
