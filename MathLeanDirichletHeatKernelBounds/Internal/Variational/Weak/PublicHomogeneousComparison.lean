/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicHomogeneousBounds

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding

/-! Comparison for two actual homogeneous public weak solutions, using the
full interaction energies supplied explicitly and genuine continuous traces. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

/-- Ordered initial and exterior data imply comparison of homogeneous weak solutions with finite
full interaction energy and continuous interior traces. -/
theorem weakSolution_zero_comparison_of_fullInteraction
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) {K : Kernel d}
    (u v : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u (fun _ => 0))
    (hv : IsWeakSolution s K (Ioo a b) D v (fun _ => 0))
    (huEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hvEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => v (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] v)
    (hᵤ hᵥ : ℝ → Lp ℝ 2 (volume.restrict D))
    (hInitial : (hᵤ a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (hᵥ a : Space d → ℝ))
    (hᵤcont : ContinuousOn hᵤ (Icc a b))
    (hᵥcont : ContinuousOn hᵥ (Icc a b))
    (hᵤtrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hᵤ τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x)))
    (hᵥtrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hᵥ τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => v (τ, x)))
    {Lambda : ℝ} (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) :
    (∀ t ∈ Icc a b,
      (hᵤ t : Space d → ℝ) ≤ᵐ[volume.restrict D]
        (hᵥ t : Space d → ℝ)) ∧
      u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ D)] v := by
  have huOriginal := hu
  have hvOriginal := hv
  rcases hu with ⟨_, hD, hDbounded, huMeas, _, _, huMixed, _, huTail, _⟩
  rcases hv with ⟨_, _, _, hvMeas, _, _, hvMixed, _, hvTail, _⟩
  have huMeasD : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) :=
    huMeas.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have hvMeasD : AEStronglyMeasurable v
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) :=
    hvMeas.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have huL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl (Ioo a b)
      measure_Ioo_lt_top D hDbounded.measure_lt_top u huMeasD huMixed
  have hvL2 : MemLp v 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl (Ioo a b)
      measure_Ioo_lt_top D hDbounded.measure_lt_top v hvMeasD hvMixed
  let Gzero : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := 0
  let kzero : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  have hkzero : Integrable kzero (volume.restrict (Ioo a b)) := by
    exact integrable_zero ℝ (Lp ℝ 2 (volume.restrict D)) _
  have hGorder : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ w : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          Hs.toL2 s (w : Hs d s) → Gzero τ w ≤ Gzero τ w := by
    filter_upwards [] with τ
    intro w _
    exact le_rfl
  have hkorder : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (kzero τ : Space d → ℝ) ≤ᵐ[volume.restrict D]
        (kzero τ : Space d → ℝ) := by
    filter_upwards [] with τ
    exact Filter.Eventually.of_forall fun x => le_rfl
  have hweakᵤ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hᵤ τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => u (τ, x)) (energyTestRep w)) =
        (∫ τ in Ioo a b, η τ * Gzero τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kzero τ)
            (HsZero.toL2Domain s D w)) := by
    intro η hη hc hηI w
    have hLaw := weakSolution_zero_tensor_pivot_equation
      hd s a b hs0 hs1 u huOriginal hᵤ hᵤtrace η hη hc hηI w
    simpa only [Gzero, kzero] using hLaw
  have hweakᵥ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hᵥ τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => v (τ, x)) (energyTestRep w)) =
        (∫ τ in Ioo a b, η τ * Gzero τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kzero τ)
            (HsZero.toL2Domain s D w)) := by
    intro η hη hc hηI w
    have hLaw := weakSolution_zero_tensor_pivot_equation
      hd s a b hs0 hs1 v hvOriginal hᵥ hᵥtrace η hη hc hηI w
    simpa only [Gzero, kzero] using hLaw
  exact orderedPhysical_dualL1_comparison hd s a b hs0 hs1 hab D hD
    u v huMeas hvMeas huL2 hvL2 huEnergy hvEnergy huTail hvTail hExterior
    hᵤ hᵥ hᵤcont hᵥcont hᵤtrace hᵥtrace hLambda hKm hK Gzero Gzero
    kzero kzero hkzero hkzero hGorder hkorder hInitial hweakᵤ hweakᵥ

end MathLeanDirichletHeatKernelBounds.Internal.Variational
