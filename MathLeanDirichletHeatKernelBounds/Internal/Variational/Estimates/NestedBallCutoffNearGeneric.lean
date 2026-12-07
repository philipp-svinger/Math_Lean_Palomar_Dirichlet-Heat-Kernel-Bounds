/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffNearBounds

/-! A public near-error estimate for the actual signed commutator of any
bounded gap-Lipschitz spatial cutoff. The half normalization is retained. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- Every bounded gap-Lipschitz cutoff has an absolutely integrable signed
near error. The coefficient is exactly the radial-majorant constant, including
the form's half normalization. -/
theorem nestedBallCutoff_near_error_integrable_bound
    (hd : 0 < d) {s Cchi rho sigma Cnear : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hCchi : 0 ≤ Cchi)
    (x0 : Space d) (hrs : rho < sigma)
    (hCnear : Cnear = (Cchi ^ 2 + 1) *
      ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)))
    (eta : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta)
    (Λ : ℝ) (K : Kernel d) (hΛ : 0 ≤ Λ) (t : ℝ)
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (u : Space d → ℝ)
    (hu : MemLp u 2 (volume.restrict (Metric.ball x0 sigma))) :
    IntegrableOn
      (fun z : Space d × Space d =>
        u z.1 * u z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal)
      (Metric.ball x0 sigma ×ˢ Metric.ball x0 sigma) volume ∧
    |(1 / 2 : ℝ) *
        ∫ z : Space d × Space d in
          Metric.ball x0 sigma ×ˢ Metric.ball x0 sigma,
          u z.1 * u z.2 * (eta z.1 - eta z.2) ^ 2 *
            (K t z.1 z.2).toReal| ≤
      Cnear * Λ * (sigma - rho) ^ (-2 * s) *
        (∫ x : Space d in Metric.ball x0 sigma, (u x) ^ 2) := by
  exact arbitraryCutoff_near_error_bound hd hs0 hs1 hCchi x0 hrs hCnear eta hrange hlip
    Λ K hΛ t hKm hK u hu

end MathLeanDirichletHeatKernelBounds.Internal.Variational
