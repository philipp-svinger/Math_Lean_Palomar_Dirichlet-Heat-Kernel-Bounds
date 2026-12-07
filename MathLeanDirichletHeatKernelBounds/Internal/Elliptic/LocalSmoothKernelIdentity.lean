/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalEnergyTranslationPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SymmetricKernelPairingCutoffRemoval

/-! The actual smooth-test identity for local energy inputs with a finite
weighted tail. The public energy form carries the factor one half. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- All integrability needed for the smooth-test identity is produced from
local energy, exterior measurability and the weighted tail. In particular,
no global `Hˢ` assumption or untruncated first-difference integrability is
imposed on the first input. -/
theorem local_energy_smooth_kernel_identity
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hlowerupper : lower ≤ upper)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hU : MeasurableSet U)
    (hDU : closure D ⊆ U) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (u φ : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (htail : weightedTailNorm s u < ⊤)
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (hsupport : Function.support φ ⊆ D) :
    Integrable (fun x : Space d => u x * (∫ h : Space d,
        (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal)) volume ∧
      2 * energyForm (fun _ : ℝ => K0) 0 u φ =
        ∫ x : Space d, u x * (∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal) := by
  have hdisp := local_energy_displacement_pairing hd hs0 hs1 hlower hlowerupper
    D U hD hDmeas hU hDU δ hδ hsep K0 hK htrans u φ hu hext htail
    hφ hcompact hsupport
  have hident := symmetric_kernel_pairing_cutoff_removal hd hs0 hs1 hlower
    hlowerupper K0 hK htrans φ hφ hcompact u hdisp.1 htail hdisp.2.1
  exact ⟨hident.2.1, hdisp.2.2.symm.trans hident.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal
