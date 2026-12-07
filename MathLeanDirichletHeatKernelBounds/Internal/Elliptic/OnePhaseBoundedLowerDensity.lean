/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedPositiveSubball
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubballVolumeFraction

/-! Positive-phase lower density for the actual bounded finite-interaction
minimum class. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The positive phase occupies a fixed fraction of each sufficiently small
ball centered at the original free-boundary point. -/
theorem onePhase_bounded_positive_phase_lower_density_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x z b, K0 (x + b) (z + b) = K0 x z) →
        ∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
          closedBall (0 : Space d) 1 ⊆ D →
          ∀ u : InteractionLift d s D,
            (∀ v : InteractionLift d s D,
              (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
                (u : Space d → ℝ) →
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (u : Space d → ℝ) (u : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (v : Space d → ℝ) (v : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (v : Space d → ℝ) x})).toReal) →
            (∀ q, 0 ≤ u q ∧ u q ≤ 1) →
            ContinuousOn (u : Space d → ℝ) D → u 0 = 0 →
            (0 : Space d) ∈ closure {q | 0 < u q} →
            ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
              C ≤ (volume : Measure (Space d)).real
                (ball (0 : Space d) r ∩ {q | 0 < u q}) /
                (volume : Measure (Space d)).real (ball (0 : Space d) r) := by
  obtain ⟨ρ, hρ, hρsmall, hsubball⟩ :=
    onePhase_bounded_positive_subball_exists hd hs hs1 hlower hupper M hM
  refine ⟨ρ ^ d, pow_pos hρ d, ?_⟩
  intro K0 hK htrans D hDopen hDbounded hDunit u hminimum hrange
    hcontinuous hzero hclosure r hr hrsmall
  obtain ⟨x, hx, hball⟩ := hsubball K0 hK htrans D hDopen hDbounded hDunit
    u hminimum hrange hcontinuous hzero hclosure r hr hrsmall
  exact subball_volume_fraction_lower_bound hd (0 : Space d) x
    {q | 0 < u q} hρ hr hball

end MathLeanDirichletHeatKernelBounds.Internal
