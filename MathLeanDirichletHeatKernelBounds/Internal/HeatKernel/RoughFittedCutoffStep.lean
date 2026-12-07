/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletCutoffSurvivalStep
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughForwardKernelColumns
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling

/-! Fitted cutoff survival for measurable kernels on bounded open domains. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- A nonnegative load with a quantitative initial cutoff moment survives one
fitted step for both the original and reflected Dirichlet evolutions. The
continuous evaluations identify the Harnack representatives with the actual
endpoint operators almost everywhere. -/
theorem dirichlet_rough_fitted_cutoff_survival_step_exists
    {d : ℕ} (hd : 0 < d) {s lower upper m M : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (_hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a R : ℝ) (hR : 0 < R),
        let b := a + (3 / 2) * R ^ (2 * s)
        let r := R / 8
        ∀ (ha : 0 ≤ a) (hb : b ≤ 1) (a₀ b₀ : ℝ)
          (hRevLower : b ≤ a₀ + b₀) (hRevUpper : a₀ + b₀ - a ≤ 1),
          ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
            (hEvaluations :
              has_dirichlet_evolution_evaluations hd hs hs₁ hlower hupper Ω hΩ hBounded),
          ∀ (x : Space d) (hFit : ball x (16 * R / 7) ⊆ Ω)
            (hSmall : ball x (2 * r) ⊆ Ω)
            (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
          let μ := (volume : Measure (Space d)).restrict Ω
          let H := Lp ℝ 2 μ
          let T := energyTriple hd s hs hs₁ Ω hΩ
          let v := dirichletBallCutoffTest hd s hs hs₁ Ω hΩ x r (by positivity) hSmall
          let hTime : a ≤ b := le_of_lt (lt_add_of_pos_right a
            (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _)))
          ∀ (f : H), 0 ≤ᵐ[μ] (f : Space d → ℝ) →
            ‖f‖ ^ 2 ≤ M * r ^ d → m * r ^ d ≤ ⟪f, T.inclusion v⟫_ℝ →
            ∀ᵐ y ∂μ, y ∈ ball x (3 * R / 8) →
              c ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
                hK hlower hupper a b hTime f y ∧
              c ≤ dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
                (IsEllipticKernel.reverse hK a₀ b₀) hlower hupper a b hTime f y := by
  refine (dirichlet_cutoff_survival_step_exists hd hs hs₁ hlower hupper hm hM).elim fun c
    hSurvival => ?_
  have hc := hSurvival.1
  have hStep := hSurvival.2
  refine ⟨c, hc, ?_⟩
  intro a R hR b r _ha _hb a₀ b₀ _hRevLower _hRevUpper Ω hΩ hBounded hEvaluations
    x hFit hSmall K hK μ H T v hTime f hf hNorm hMoment
  have hp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hab : a < b := by dsimp only [b]; linarith only [hp]
  let Kᵣ := reverseKernel a₀ b₀ K
  have hKᵣ : IsEllipticKernel s lower upper Kᵣ := IsEllipticKernel.reverse hK a₀ b₀
  obtain ⟨ev, he, heSec⟩ := hEvaluations a b hab K hK
  obtain ⟨evᵣ, heᵣ, heSecᵣ⟩ := hEvaluations a b hab Kᵣ hKᵣ
  have hForward := hStep a R hR Ω hΩ hBounded x hFit hSmall K hK ev he heSec f hf hNorm hMoment
  have hReverse := hStep a R hR Ω hΩ hBounded x hFit hSmall Kᵣ hKᵣ evᵣ heᵣ heSecᵣ
    f hf hNorm hMoment
  let ht : b ∈ Ioc a b := ⟨hab, le_rfl⟩
  filter_upwards [heSec b ht f, heSecᵣ b ht f] with y hyF hyR hy
  have hyΩ : y ∈ Ω :=
    hFit (ball_subset_ball (by linarith only [hR] : 3 * R / 8 ≤ 16 * R / 7) hy)
  exact ⟨(hForward y hy).trans_eq (hyF hyΩ), (hReverse y hy).trans_eq (hyR hyΩ)⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
