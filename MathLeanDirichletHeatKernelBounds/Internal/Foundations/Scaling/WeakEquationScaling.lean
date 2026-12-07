/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.WeakSolutionTransport

open MeasureTheory
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

/-- The public tested triple-integrand certificate transports to the
normalized test and scaled kernel. -/
theorem public_solution_normalized_triple {d : ℕ}
    (s : ℝ) (K : Kernel d) (I : Set ℝ) (D : Set (Space d))
    (u f φ φt : SpaceTime d → ℝ)
    (h : IsWeakSolution s K I D u f)
    (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Integrable
      (fun z : ℝ × Space d × Space d =>
        energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) z.1
          (fun x => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O (z.1, x)))
          (fun x => φ (spacetimeAffine t₀ x₀ R s hR O (z.1, x))) z.2)
      (volume.restrict ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ Set.univ)) := by
  have hpair := (h.2.2.2.2.2.2.2.2.2 φ φt hφ).2.2.1
  change Integrable
      (fun z : ℝ × Space d × Space d =>
        energyIntegrand K z.1 (fun x => u (z.1, x))
          (fun x => φ (z.1, x)) z.2)
      (volume.restrict (I ×ˢ Set.univ)) at hpair
  simpa [spacetimeAffine] using
    (energyIntegrand_time_rescale_integrable K s a⁻¹ 1 I
      h.1.measurableSet (fun t x => u (t, x)) (fun t x => φ (t, x))
      hpair t₀ x₀ R hR O)

/-- The normalized energy-form integral has the exact `a⁻¹ R⁻ᵈ` factor
for a public solution and a legal original-variable test. -/
theorem public_solution_normalized_form {d : ℕ}
    (s : ℝ) (K : Kernel d) (I : Set ℝ) (D : Set (Space d))
    (u f φ φt : SpaceTime d → ℝ)
    (h : IsWeakSolution s K I D u f)
    (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (∫ t in timeAffine t₀ R s hR ⁻¹' I,
      energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O (t, x)))
        (fun x => φ (spacetimeAffine t₀ x₀ R s hR O (t, x)))) =
      a⁻¹ * R ^ (-(d : ℝ)) *
        (∫ t in I, energyForm K t (fun x => u (t, x))
          (fun x => φ (t, x))) := by
  have hpair := (h.2.2.2.2.2.2.2.2.2 φ φt hφ).2.2.1
  change Integrable
      (fun z : ℝ × Space d × Space d =>
        energyIntegrand K z.1 (fun x => u (z.1, x))
          (fun x => φ (z.1, x)) z.2)
      (volume.restrict (I ×ˢ Set.univ)) at hpair
  simpa [spacetimeAffine] using
    (energyForm_time_rescale_of_triple_integrable K s a⁻¹ 1 I
      h.1.measurableSet (fun t x => u (t, x)) (fun t x => φ (t, x))
      hpair t₀ x₀ R hR O)

end MathLeanDirichletHeatKernelBounds.Internal.WeakSolutionTransport
