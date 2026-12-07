/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedOptimalHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseContinuousInteractionMinimum

/-! Optimal C^s representatives of actual bounded finite-interaction minima. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open scoped ENNReal

/-- An actual one-phase minimum bounded between zero and one almost everywhere
has an AE-equivalent continuous, pointwise bounded minimum with optimal C^s
control on the half ball. Raw continuity and pointwise bounds are constructed
inside the proof. -/
theorem onePhase_bounded_minimizer_cs_interactionLift_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      closedBall (0 : Space d) 1 ⊆ D →
      ∀ (u : InteractionLift d s D),
      (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ 1) →
      (∀ z : InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u q) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z q) +
          M * (volume (D ∩ {x | 0 < z x})).toReal) →
      ∃ v : InteractionLift d s D,
        (v : Space d → ℝ) =ᵐ[volume] (u : Space d → ℝ) ∧
        ContinuousOn (v : Space d → ℝ) D ∧
        (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
        (∀ z : InteractionLift d s D,
          (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (v : Space d → ℝ) →
          (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 v v q) +
            M * (volume (D ∩ {x | 0 < v x})).toReal ≤
          (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z q) +
            M * (volume (D ∩ {x | 0 < z x})).toReal) ∧
        ∀ x ∈ ball (0 : Space d) (1/2 : ℝ),
        ∀ y ∈ ball (0 : Space d) (1/2 : ℝ),
          |v x-v y| ≤ C*‖x-y‖^s := by
  obtain ⟨C, hC, hcs⟩ :=
    onePhase_bounded_minimizer_raw_cs_exists hd hs hs1 hlower hupper M hM
  refine ⟨C, hC, ?_⟩
  intro K0 hK htrans D hD hbD hunit u hu hminimum
  obtain ⟨v, hvu, hvcont, hvbound, hvminimum⟩ :=
    onePhase_bounded_minimizer_continuous_interactionLift_exists
      hd hs hs1 hlower hupper K0 hK htrans D hD hbD u hu M hM hminimum
  refine ⟨v, hvu, hvcont, hvbound, hvminimum, ?_⟩
  exact hcs K0 hK htrans D hD hbD hunit v hvminimum hvbound hvcont

end MathLeanDirichletHeatKernelBounds.Internal
