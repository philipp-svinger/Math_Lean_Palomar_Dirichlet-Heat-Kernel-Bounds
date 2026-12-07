/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PowerSpatialEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.GivenCutoffPowerSupport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedPowerSpatialEnergy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual spatial power energy for a supplied nested cutoff. The local mass
stays on `B(2R)` while the near/far radial profile is at the independent gap
`delta`. The signed exterior split follows KW2022I, MSgen, lines 1298–1425.
No PDE identity or Harnack conclusion is used here. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal

/-- Joint data-only spatial power Caccioppoli estimate and coarse signed
lower bound for a given nested cutoff. The signed lower bound retains the
scalar cutoff error without the inverse-square power coefficient.
The raw function is
only almost everywhere nonnegative; the proof replaces it by a measurable
nonnegative representative and transfers the original signed integrability. -/
theorem given_power_spatial_energy_exists
    (hd : 0 < d) {s lambda Lambda : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {Cchi : ℝ} (hCchi : 0 ≤ Cchi) :
    ∃ Cdata : ℝ, 0 < Cdata ∧
      ∀ (theta : ℝ), theta < 1 → theta ≠ 0 →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
        (delta : ℝ), 0 < delta → delta ≤ R →
        ∀ (eta : Space d → ℝ), Measurable eta →
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) →
        Function.support eta ⊆ Metric.ball x₀ (R / 2) →
        LipschitzWith (Real.toNNReal (Cchi / delta)) eta →
        ∀ (u : Space d → ℝ), AEMeasurable u volume →
        (∀ᵐ x ∂volume, 0 ≤ u x) →
        MemLp u 2 (volume.restrict (Metric.ball x₀ (2 * R))) →
        ∀ (ε : ℝ), 0 < ε →
        let τ := eta
        let U := fun x => u x + ε
        let w := fun x => τ x * U x ^ (theta / 2)
        Integrable (energyIntegrand K t u
          (fun x => -(τ x) ^ 2 * U x ^ (theta - 1))) volume →
        MemHs s w ∧
          (lambda * (1 - theta) / (4 * theta ^ 2)) *
              (fractionalEnergy s Set.univ Set.univ w).toReal ≤
            energyForm K t u (fun x => -(τ x) ^ 2 * U x ^ (theta - 1)) +
              Cdata * (1 + 2 / (1 - theta) + (1 - theta) / theta ^ 2) *
                delta ^ (-2 * s) *
                  (∫ x in Metric.ball x₀ (2 * R), U x ^ theta) ∧
          -Cdata * (1 + 2 / (1 - theta)) * delta ^ (-2 * s) *
              (∫ x in Metric.ball x₀ (2 * R), U x ^ theta) ≤
            energyForm K t u (fun x => -(τ x) ^ 2 * U x ^ (theta - 1)) := by
  obtain ⟨Cdata, hCdata, hbuffered⟩ :=
    buffered_power_spatial_energy_exists hd hs0 hs1 hlambda hLambda hCchi
  refine ⟨Cdata, hCdata, ?_⟩
  intro theta htheta htheta0 K hK t x₀ R hR delta hdelta hdeltaR
    eta hetaMeas hrange hsupport hlip u hu hu0 hu2 ε hε
  have hR₂ : 0 < 2 * R := by positivity
  have hdeltaR₂ : delta ≤ 2 * R := by linarith
  have hsupport₂ : Function.support eta ⊆ Metric.ball x₀ (2 * R - delta) :=
    hsupport.trans (Metric.ball_subset_ball (by linarith))
  exact hbuffered theta htheta htheta0 K hK t x₀ (2 * R) hR₂ delta hdelta hdeltaR₂
    eta hetaMeas hrange hsupport₂ hlip u hu hu0 hu2 ε hε

end MathLeanDirichletHeatKernelBounds.Internal.Interior
