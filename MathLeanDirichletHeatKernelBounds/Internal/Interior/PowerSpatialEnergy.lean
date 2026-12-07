/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PowerSpatialCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedPowerSpatialEnergy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-time actual power Caccioppoli estimate for the symmetric elliptic
kernel. The only energy input is integrability of the original signed test.
The proof localizes the pair estimate to `B(2R)^2`; cross pairs use the
cutoff's actual support gap and the exterior radial majorant. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- Data-only fixed-time spatial power Caccioppoli estimate. The raw function is
only almost everywhere nonnegative; the proof replaces it by a measurable
nonnegative representative and transfers the original signed integrability. -/
theorem actual_power_spatial_energy_exists
    (hd : 0 < d) {s lambda Lambda : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cdata : ℝ, 0 < Cdata ∧
      ∀ (theta : ℝ), theta < 1 → theta ≠ 0 →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
        (u : Space d → ℝ), AEMeasurable u volume →
        (∀ᵐ x ∂volume, 0 ≤ u x) →
        MemLp u 2 (volume.restrict (Metric.ball x₀ (2 * R))) →
        ∀ (ε : ℝ), 0 < ε →
        let τ := ballCutoff x₀ R hR
        let U := fun x => u x + ε
        let w := fun x => τ x * U x ^ (theta / 2)
        Integrable (energyIntegrand K t u
          (fun x => -(τ x) ^ 2 * U x ^ (theta - 1))) volume →
        MemHs s w ∧
          (lambda * (1 - theta) / (4 * theta ^ 2)) *
              (fractionalEnergy s Set.univ Set.univ w).toReal ≤
            energyForm K t u (fun x => -(τ x) ^ 2 * U x ^ (theta - 1)) +
              Cdata * (1 + 2 / (1 - theta) + (1 - theta) / theta ^ 2) *
                R ^ (-2 * s) *
                  (∫ x in Metric.ball x₀ (2 * R), U x ^ theta) := by
  obtain ⟨Cchi, hCchi⟩ := ballCutoff_lipschitz_scale (d := d)
  obtain ⟨Cdata, hCdata, hbuffered⟩ :=
    buffered_power_spatial_energy_exists hd hs0 hs1 hlambda hLambda Cchi.coe_nonneg
  refine ⟨Cdata, hCdata, ?_⟩
  intro theta htheta htheta0 K hK t x₀ R hR u hu hu0 hu2 ε hε
  dsimp only
  intro huEnergy
  have hR₂ : 0 < 2 * R := by positivity
  have hRle : R ≤ 2 * R := by linarith
  have hsupport : Function.support (ballCutoff x₀ R hR) ⊆ Metric.ball x₀ (2 * R - R) := by
    rw [ballCutoff_support]
    exact Metric.ball_subset_ball (by linarith)
  have hLip : LipschitzWith (Real.toNNReal ((Cchi : ℝ) / R)) (ballCutoff x₀ R hR) := by
    have hcoeff : Real.toNNReal ((Cchi : ℝ) / R) = Cchi * ‖R⁻¹‖₊ := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (div_nonneg Cchi.coe_nonneg hR.le), NNReal.coe_mul,
        coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_mul_inv]
    rw [hcoeff]
    exact hCchi x₀ R hR
  obtain ⟨hw, henergy, _⟩ := hbuffered theta htheta htheta0 K hK t x₀ (2 * R) hR₂
    R hR hRle (ballCutoff x₀ R hR) (ballCutoff_contDiff x₀ R hR).continuous.measurable
    (ballCutoff_mem_Icc x₀ R hR) hsupport hLip u hu hu0 hu2 ε hε huEnergy
  exact ⟨hw, henergy⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
