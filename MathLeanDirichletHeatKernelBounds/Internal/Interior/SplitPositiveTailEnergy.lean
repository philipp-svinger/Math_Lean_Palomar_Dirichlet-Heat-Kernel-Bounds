/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Interior.SignedSplitPositiveTailEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive-level coercivity with a fixed-parent exterior tail.

The far commutator is split into an intermediate annulus and the complement of
one fixed parent ball. Only the annular term loses the cutoff weight. The
exterior term retains exactly the mass paired with a spatially constant source.
This is the static ingredient of Kassmann2024-v2-main.tex, lines 736–794.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

variable {d : ℕ}

/-- Static positive-level coercivity with constants fixed before the kernel,
time, geometry, function, level and cutoff. The fixed-parent exterior error
retains its actual cutoff-weighted mass, allowing cancellation against a
spatially constant time-primitive source at a later PDE application. -/
theorem givenCutoff_split_positive_tail_energy_lower_bound
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {lambda Lambda : ℝ} (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Cchi : ℝ) (hCchi : 0 ≤ Cchi) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (t : ℝ) (x₀ : Space d) (R rho sigma : ℝ),
    0 < R → 0 < sigma → sigma / 2 ≤ rho → rho < sigma → sigma ≤ 3 * R / 4 →
    ∀ (u : SpaceTime d → ℝ), Measurable (fun x : Space d => u (t, x)) →
    (∀ x, 0 ≤ u (t, x)) →
    MemLocalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R) (fun x => u (t, x)) →
    weightedTailNorm s (fun x => u (t, x)) < ∞ →
    tail s (sigma / 2) x₀ u t < ∞ →
    ∀ (k : ℝ), 0 ≤ k →
    ∀ (eta : Space d → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) eta →
    (∀ x, eta x ∈ Icc (0 : ℝ) 1) →
    (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) →
    tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) →
    LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta →
    MemHs s (fun x => eta x * levelPositivePart k (u (t, x))) ∧
    MemHs s (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ∧
    Integrable (energyIntegrand K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
    Integrable (energyIntegrand K t
      (fun x => eta x * levelPositivePart k (u (t, x)))
      (fun x => eta x * levelPositivePart k (u (t, x)))) volume ∧
    energyForm K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ≥
    (lambda / 2) * (fractionalEnergy s Set.univ Set.univ
      (fun x => eta x * levelPositivePart k (u (t, x)))).toReal -
    C * (sigma - rho) ^ (-2 * s) *
      (∫ x in Metric.ball x₀ sigma, (levelPositivePart k (u (t, x))) ^ 2) -
    C * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) *
      (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x))) *
      (∫ y in Metric.ball x₀ R, u (t, y)) -
    C * R ^ (-2 * s) * (tail s R x₀ u t).toReal *
      (∫ x in Metric.ball x₀ sigma, eta x ^ 2 * levelPositivePart k (u (t, x))) := by
  obtain ⟨C, hC, hEnergy⟩ :=
    givenCutoff_split_signed_positive_tail_energy_lower_bound hd hs0 hs1
      hlambda hLambda Cchi hCchi
  refine ⟨C, hC, ?_⟩
  intro K hK t x₀ R rho sigma hR hsigma hrho hrhosigma hbuffer
    u hum hunonneg hu hweighted htail k hk eta heta hrange hone houter hlip
  simpa only [abs_of_nonneg (hunonneg _)] using
    hEnergy K hK t x₀ R rho sigma hR hsigma hrho hrhosigma hbuffer
      u hum hu hweighted htail k hk eta heta hrange hone houter hlip

end MathLeanDirichletHeatKernelBounds.Internal.Interior
