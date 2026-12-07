/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffEnergyIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Nested-cutoff energy lower bounds for positive level truncations. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

variable {d : ℕ}

/-- The nested cutoff can be tested against a positive level truncation while
retaining the original unabsorbed far-tail term. The cutoff is chosen from the
geometry before the kernel, solution, time, or level is supplied. -/
theorem exists_nested_ball_cutoff_level_energy_lower_bound
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        Cnear = (Cchi ^ 2 + 1) *
          ((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) *
              ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
        ∀ (x₀ : Space d) (R rho sigma : ℝ),
          0 < R → R / 2 ≤ rho → rho < sigma → sigma ≤ R →
          ∃ eta : Space d → ℝ,
            ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
            (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
            (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
            HasCompactSupport eta ∧
            tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
            LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
            ∀ {lambda Lambda : ℝ} {K : Kernel d},
              0 < lambda → lambda ≤ Lambda →
              IsEllipticKernel s lambda Lambda K →
              ∀ (t : ℝ) (u : SpaceTime d → ℝ) (k : ℝ), 0 ≤ k →
                MemLocalEnergy s (Metric.ball x₀ sigma) (Metric.ball x₀ sigma)
                  (fun x => u (t, x)) →
                AEMeasurable (fun y : Space d => u (t, y))
                  ((volume : Measure (Space d)).restrict
                    (Metric.ball x₀ sigma)ᶜ) →
                weightedTailNorm s (fun y : Space d => u (t, y)) < ∞ →
                tail s (R / 2) x₀ u t < ∞ →
                MemHs s
                  (fun x => eta x * levelPositivePart k (u (t, x))) ∧
                MemHs s
                  (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ∧
                Integrable
                  (energyIntegrand K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
                Integrable
                  (energyIntegrand K t
                    (fun x => eta x * levelPositivePart k (u (t, x)))
                    (fun x => eta x * levelPositivePart k (u (t, x)))) volume ∧
                energyForm K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ≥
                  (lambda / 2) *
                    (∫ z : Space d × Space d in
                      Metric.ball x₀ rho ×ˢ Metric.ball x₀ rho,
                      (gagliardoDifference s
                        (fun x => levelPositivePart k (u (t, x))) z) ^ 2) -
                  Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
                    (∫ x : Space d in Metric.ball x₀ sigma,
                      (levelPositivePart k (u (t, x))) ^ 2) -
                  Lambda * (2 * sigma / (sigma - rho)) ^
                      ((d : ℝ) + 2 * s) *
                    (∫ x : Space d in Metric.ball x₀ sigma,
                      |levelPositivePart k (u (t, x))|) *
                    ((R / 2) ^ (-2 * s) *
                      (tail s (R / 2) x₀ u t).toReal) := by
  obtain ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, hcutoff⟩ :=
    exists_nested_ball_cutoff_signed_energy_identity hd hs0 hs1
  refine ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, ?_⟩
  intro x₀ R rho sigma hR hRrho hrhosigma hSigmaR
  obtain ⟨eta, heta, hrange, hone, hcompact, hsupport, hlip, _⟩ :=
    hcutoff x₀ R rho sigma hR hRrho hrhosigma hSigmaR
  refine ⟨eta, heta, hrange, hone, hcompact, hsupport, hlip, ?_⟩
  intro lambda Lambda K hlambda hLambda hK t u k hk hu hext hweighted htail
  obtain ⟨hw, hg, hraw, hcut, hglobal⟩ :=
    givenCutoff_level_energy_lower_bound hd hs0 hs1 Cchi hCchi.le
      x₀ R rho sigma hR hRrho hrhosigma hSigmaR eta heta hrange hone hsupport hlip
      hlambda hLambda hK t u k hk hu hext hweighted htail
  refine ⟨hw, hg, hraw, hcut, ?_⟩
  have hinnerLe := integral_gagliardo_sq_ball_le_cutoff_energy x₀ rho eta
    (fun x => levelPositivePart k (u (t, x))) hone hw
  have hscaled := mul_le_mul_of_nonneg_left hinnerLe (by positivity : 0 ≤ lambda / 2)
  rw [hCnearEq]
  exact (sub_le_sub_right (sub_le_sub_right hscaled _) _).trans hglobal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
