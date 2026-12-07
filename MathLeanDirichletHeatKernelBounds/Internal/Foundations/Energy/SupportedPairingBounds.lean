/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.LocalEnergyPairing

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}

/-- A local input with finite weighted tail induces an Hˢ-bounded pairing and
an epsilon--delta continuous functional on supported concrete tests. -/
theorem supported_hs_continuity
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u : Space d → ℝ)
    (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) :
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (w : Space d → ℝ) (hw : MemHs s w)
        (_hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
          w x = 0),
        |energyForm K t u w| ≤ C * ‖Hs.ofMemHs s w hw‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ (t : ℝ) (w : Space d → ℝ) (hw : MemHs s w)
        (_hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
          w x = 0),
        ‖Hs.ofMemHs s w hw‖ < η → |energyForm K t u w| < ε) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ) (w₁ w₂ : Space d → ℝ)
      (hw₁ : MemHs s w₁) (hw₂ : MemHs s w₂)
      (_hz₁ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w₁ x = 0)
      (_hz₂ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w₂ x = 0),
      |energyForm K t u w₁ - energyForm K t u w₂| ≤
        L * ‖Hs.ofMemHs s w₁ hw₁ - Hs.ofMemHs s w₂ hw₂‖) := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hbound⟩ :=
    localEnergy_testPair_hs_bound hd hs hK hlambda hLambda D U
      hD hDmeas hU hDU δ hδ hsep
  let C : ℝ := (Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) +
    Λ * C₁ * δ ^ (-2 * s) * ‖hu.2.1.toLp u‖ +
    Λ * C₂ * (weightedTailNorm s u).toReal * C₃
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨C, hC, ?_⟩,
    localEnergy_testPair_continuous_at_zero hd hs hK hlambda hLambda
      D U hD hDmeas hU hDU δ hδ hsep u hu hext hutail,
    localEnergy_testPair_lipschitz hd hs hK hlambda hLambda
      D U hD hDmeas hU hDU δ hδ hsep u hu hext hutail⟩
  intro t w hw hwzero
  exact hbound t u w hu hext hutail hw hwzero

end MathLeanDirichletHeatKernelBounds.Internal.LocalEnergyPairing
