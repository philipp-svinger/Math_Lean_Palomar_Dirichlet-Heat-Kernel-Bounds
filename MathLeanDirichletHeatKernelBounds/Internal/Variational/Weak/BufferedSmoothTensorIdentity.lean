/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalSmoothKernelIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffData
import Mathlib.Tactic.Ring

/-! The smooth spatial operator equals the buffered variational form after time integration. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

/-- Restore the energy form on the original representative, with its symmetric
operator factor (1/2). The support of the smooth factor lies in the inner domain. -/
theorem buffered_smooth_tensor_energy_identity
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (I : Set ℝ) (D U : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (huL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ⊤)
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ⊤)
    (η : ℝ → ℝ) (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφD : Function.support φ ⊆ D) :
    (∫ t in I, η t * energyForm (fun _ => K₀) t (fun x => u (t, x)) φ) =
      (1 / 2 : ℝ) * (∫ t in I, ∫ x : Space d, u (t, x) * η t *
        (∫ h : Space d, (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal)) := by
  let L (x : Space d) := ∫ h : Space d,
    (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal
  have hSec := localEnergy_tail_ae s I D U u hu huL2 hE hTail
  obtain ⟨δ, hδ, hSep⟩ := publicBuffer_separation hDb hU hDU
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hSec] with t ht
  have hAct := (local_energy_smooth_kernel_identity hd hs hs₁ hlower hupper
    D U hDb hD.measurableSet hU.measurableSet hDU δ hδ hSep K₀ hK htrans
    (fun x => u (t, x)) φ ⟨ht.1.aemeasurable.restrict, ht.2.1, ht.2.2.1⟩
    ht.1.aemeasurable.restrict ht.2.2.2 hφ hφc hφD).2
  change 2 * energyForm (fun _ => K₀) 0 (fun x => u (t, x)) φ =
    (∫ x : Space d, u (t, x) * L x) at hAct
  have hTime : energyForm (fun _ : ℝ => K₀) t (fun x => u (t, x)) φ =
    energyForm (fun _ : ℝ => K₀) 0 (fun x => u (t, x)) φ := rfl
  have hRearrange : (∫ x : Space d, u (t, x) * η t * L x) =
      η t * ∫ x : Space d, u (t, x) * L x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  calc
    _ = (1 / 2 : ℝ) * (η t *
        (2 * energyForm (fun _ => K₀) 0 (fun x => u (t, x)) φ)) := by rw [hTime]; ring
    _ = (1 / 2 : ℝ) * (∫ x : Space d, u (t, x) * η t * L x) := by rw [hAct, hRearrange]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
