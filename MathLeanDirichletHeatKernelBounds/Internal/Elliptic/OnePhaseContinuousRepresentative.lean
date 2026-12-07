/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePhysicalBoundedHolderRepresentative
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalContinuousRepresentativeGluing
import Mathlib.Tactic.Linarith

/-! Continuous representatives of bounded one-phase minima on open domains.
The local Campanato data and local representatives are produced internally.
This is preliminary continuity, not the optimal boundary Cs estimate.
-/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set Metric
open scoped ENNReal

/-- Every globally bounded one-phase minimum has a continuous AE representative
on its actual open domain. Local representatives are glued using full support
and a countable cover; the original raw representative need not be continuous. -/
theorem onePhase_bounded_minimizer_continuous_representative_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ∀ (u : Variational.InteractionLift d s D),
      (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ 1) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : Variational.InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u y) +
            M*(volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z y) +
            M*(volume (D ∩ {x | 0 < z x})).toReal) →
      ∃ w : D → ℝ, Continuous w ∧
        ∀ᵐ x ∂(volume : Measure (Space d)).comap (Subtype.val : D → Space d),
          u x.val = w x := by
  intro K0 hK htrans D hD hbD u hu M hM hminimum
  apply Elliptic.exists_continuous_ae_representative_of_ball_representatives
    D hD (u : Space d → ℝ)
  intro x hx
  obtain ⟨δ, hδ, hballδ⟩ := Metric.isOpen_iff.mp hD x hx
  let L : ℝ := δ/4
  have hL : 0 < L := by dsimp [L]; positivity
  have hBD : ball x (2*L) ⊆ D := by
    apply (ball_subset_ball (show 2*L ≤ δ by dsimp [L]; linarith only [hδ])).trans
    exact hballδ
  obtain ⟨C, hC, hphysical⟩ :=
    onePhase_physical_bounded_minimizer_holder_representative_exists
      hd hs hs1 hlower hupper L hL
  obtain ⟨w, hwcont, hwae, hwHolder⟩ :=
    hphysical x K0 hK htrans D hD hbD hBD u hu M hM hminimum
  refine ⟨L/4, by positivity, ?_, w, hwcont, hwae⟩
  exact (ball_subset_ball (show L/4 ≤ 2*L by linarith only [hL])).trans hBD

end MathLeanDirichletHeatKernelBounds.Internal
