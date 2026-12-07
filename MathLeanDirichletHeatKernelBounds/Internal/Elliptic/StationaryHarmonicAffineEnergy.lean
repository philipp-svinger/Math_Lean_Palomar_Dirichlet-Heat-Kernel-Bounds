/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HsAffineTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling

/-! Affine coordinates for the stationary global-energy harmonic replacement. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The exact energy equation transports over every rescaled zero-exterior
test. The harmonic replacement may be only almost everywhere measurable. -/
theorem stationary_harmonic_memHs_comp_spatialAffine
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (D : Set (Space d)) (v : Space d → ℝ) (hv : MemHs s v)
    (hForm : ∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let A := spatialAffine x₀ R hR O
    let v₀ (x : Space d) := v (A x)
    let K₀ (x y : Space d) := ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (A x) (A y)
    MemHs s v₀ ∧ ∀ p : HsZero d s (A ⁻¹' D),
      energyForm (fun _ : ℝ => K₀) 0 v₀ (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro A v₀ K₀
  refine ⟨by simpa only [one_mul] using hv.comp_spatialAffine s 1 x₀ R hR O, ?_⟩
  intro p
  obtain ⟨q, hq⟩ := exists_hsZero_of_spatialAffine s 1 (one_ne_zero : (1 : ℝ) ≠ 0)
    D x₀ R hR O p
  let q₀ : Space d → ℝ := Hs.toL2 s (q : Hs d s)
  have hTime : timeAffine 0 R s hR 0 = 0 := by simp [timeAffine_apply]
  have hInt : Integrable (energyIntegrand (fun _ : ℝ => K) (timeAffine 0 R s hR 0) v q₀)
      (volume : Measure (Space d × Space d)) := by
    rw [hTime]
    exact energyIntegrand_integrable hd hK hlower hupper 0 v q₀ hv (Hs.memHs_rep s (q : Hs d s))
  have hPull := energyForm_rescale_of_integrable (fun _ : ℝ => K) s 1 1
    v q₀ 0 x₀ R hR O 0 hInt
  have hScale : energyFormScaledKernel (fun _ : ℝ => K) s 0 x₀ R hR O = (fun _ => K₀) := rfl
  rw [hTime, hForm q, mul_zero, hScale] at hPull
  have hPull' : energyForm (fun _ : ℝ => K₀) 0 v₀ (fun x => q₀ (A x)) = 0 := by
    simpa only [one_mul] using hPull
  have hAE : (fun x => q₀ (A x)) =ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) := by
    simpa only [one_mul] using hq
  exact (energyForm_congr_ae (fun _ : ℝ => K₀) 0 EventuallyEq.rfl hAE).symm.trans hPull'

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
