/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.InteractionLiftAffineTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HsAffineTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import Mathlib.Tactic.NormNum

/-! Spatial rescaling of an actual stationary harmonic interaction lift.
Only supported test corrections require global Sobolev membership. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Variational
open scoped ENNReal

/-- Affine pullback preserves the actual stationary harmonic equation. The
transported lift has exactly the pulled-back function, and every rescaled
Sobolev test is obtained from a physical supported test. -/
theorem exists_harmonic_interactionLift_spatialAffine
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ} (hs : 0 < s)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lambda Lambda (fun _ => K0))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (u : InteractionLift d s D)
    (hform : ∀ p : HsZero d s D,
      energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ∃ v : InteractionLift d s (spatialAffine x₀ R hR O ⁻¹' D),
      (∀ x, v x = u (spatialAffine x₀ R hR O x)) ∧
      ∀ p : HsZero d s (spatialAffine x₀ R hR O ⁻¹' D),
        energyForm (rescaleKernel (fun _ => K0) s 0 x₀ R hR O) 0 v
          (Hs.toL2 s (p : Hs d s)) = 0 := by
  obtain ⟨v, hv⟩ := exists_interactionLift_spatialAffine hd s hs 1 D hD u x₀ R hR O
  refine ⟨v, ?_, ?_⟩
  · intro x
    simpa only [one_mul] using hv x
  · intro p
    obtain ⟨w, hw⟩ := exists_hsZero_of_spatialAffine s 1 (by norm_num)
      D x₀ R hR O p
    have hint := interactionLift_pair_integrable hd hK hlambda hLambda
      (timeAffine 0 R s hR 0) u w
    have hscale := energyForm_rescale_of_integrable (fun _ => K0) s 1 1
      (u : Space d → ℝ) (Hs.toL2 s (w : Hs d s)) 0 x₀ R hR O 0 hint
    have hz : energyForm (fun _ => K0) (timeAffine 0 R s hR 0) u
        (Hs.toL2 s (w : Hs d s)) = 0 := hform w
    calc
      _ = energyForm (rescaleKernel (fun _ => K0) s 0 x₀ R hR O) 0
          (fun x => 1 * u (spatialAffine x₀ R hR O x))
          (fun x => 1 * Hs.toL2 s (w : Hs d s) (spatialAffine x₀ R hR O x)) :=
        energyForm_congr_ae _ 0 (Filter.Eventually.of_forall hv) hw.symm
      _ = 1 * 1 * R ^ (2 * s - d) *
          energyForm (fun _ => K0) (timeAffine 0 R s hR 0) u
            (Hs.toL2 s (w : Hs d s)) := hscale
      _ = 0 := by rw [hz, mul_zero]

end MathLeanDirichletHeatKernelBounds.Internal
