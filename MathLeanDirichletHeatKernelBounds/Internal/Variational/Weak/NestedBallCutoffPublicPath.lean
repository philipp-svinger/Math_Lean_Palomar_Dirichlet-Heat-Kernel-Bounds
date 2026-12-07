/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NestedBallCutoffTestingPath

/-! A nested spatial cutoff of an actual public weak solution has a represented
zero-exterior `L²(I; Hˢ)` path and an explicit regional energy bound. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- An actual public weak solution with zero exterior values on the enclosing
ball has a nested-cutoff zero-exterior energy path. The cutoff and constants
are chosen before the time interval, domain, kernel, or solution. The bound is
the explicit two-radius spatial globalization bound; it does not assert the
time-cutoff estimate or the radius iteration. -/
theorem publicWeak_nestedBallCutoff_energyPath_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cenergy : ℝ, 0 < Cenergy ∧
        ∀ (x₀ : Space d) (rho sigma R : ℝ),
          0 ≤ rho → rho < sigma → sigma ≤ R → 0 < R →
          ∃ eta : Space d → ℝ,
            ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
            (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
            (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
            HasCompactSupport eta ∧
            tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
            LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
            ∀ (a b : ℝ), a < b →
              ∀ (Ω : Set (Space d)), IsOpen Ω →
                ∀ (K : Kernel d) (u f : SpaceTime d → ℝ),
                  IsWeakSolution s K (Ioo a b)
                    (Ω ∩ Metric.ball x₀ R) u f →
                  u =ᵐ[volume.restrict
                    (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
                  let I : Set ℝ := Ioo a b
                  let N : Set (Space d) := Metric.ball x₀ sigma
                  let E : Set (Space d) := Ω ∩ N
                  letI : NormedAddCommGroup (HsZero d s E) := inferInstance
                  letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
                  ∃ W : Lp (HsZero d s E) 2 (volume.restrict I),
                    (∀ᵐ t ∂volume.restrict I,
                      (Hs.toL2 s
                        ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ) =ᵐ[volume]
                        (fun x => eta x * u (t, x))) ∧
                    AEStronglyMeasurable
                      (fun z : SpaceTime d => eta z.2 * u z)
                      (volume.restrict (I ×ˢ univ)) ∧
                    MemLp (fun z : SpaceTime d => eta z.2 * u z) 2
                      (volume.restrict (I ×ˢ univ)) ∧
                    (∫⁻ t in I, fractionalEnergy s univ univ
                      (fun x => eta x * u (t, x))) < ∞ ∧
                    (∫⁻ t in I, fractionalEnergy s univ univ
                      (fun x => eta x * u (t, x))) ≤
                      ENNReal.ofReal 2 *
                        (∫⁻ t in I, fractionalEnergy s N N
                          (fun x => u (t, x))) +
                      ENNReal.ofReal
                          (Cenergy * (sigma - rho) ^ (-2 * s)) *
                        (∫⁻ t in I, ∫⁻ x in N,
                          ENNReal.ofReal (u (t, x) ^ 2)) := by
  obtain ⟨Cchi, hCchi, Cenergy, hCenergy, hcutoff⟩ :=
    publicWeak_nestedBallCutoff_testingPath_exists hd hs0 hs1
  refine ⟨Cchi, hCchi, Cenergy, hCenergy, ?_⟩
  intro x₀ rho sigma R hrho hrs hSigmaR hR
  obtain ⟨eta, heta, hrange, hone, hcompact, houter, hlip, _, _, _, htest⟩ :=
    hcutoff x₀ rho sigma R hrho hrs hSigmaR hR
  refine ⟨eta, heta, hrange, hone, hcompact, houter, hlip, ?_⟩
  intro a b hab Ω hΩ K u f hu hzero
  obtain ⟨_, _, _, _, _, hpath⟩ := htest a b hab Ω hΩ K u f hu hzero
  exact hpath

end MathLeanDirichletHeatKernelBounds.Internal.Variational
