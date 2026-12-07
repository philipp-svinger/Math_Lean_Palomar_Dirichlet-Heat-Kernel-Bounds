/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.LocalEnergyAffineTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakTestScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails

/-! Actual affine transport of an interaction lift, including its weighted tail.

These internal rescaling steps use the literal transformed function. They
do not assert uniform bounds for a sequence with varying centers or radii.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The explicit weighted-tail comparison holds for an a.e. measurable raw
representative. Its geometric factor is retained. -/
theorem weightedTailNorm_spatialAffine_le_aemeasurable
    (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (v : Space d → ℝ) (hv : AEMeasurable v (volume : Measure (Space d)))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    weightedTailNorm s (fun y => v (spatialAffine x₀ R hR O y)) ≤
      ENNReal.ofReal ((R ^ d)⁻¹) *
        ENNReal.ofReal ((1 + ‖x₀‖ + R) ^ ((d : ℝ) + 2 * s)) *
          weightedTailNorm s v := by
  let S := spatialAffine x₀ R hR O
  let w := hv.mk v
  have hpre : (fun x => v (S x)) =ᵐ[volume] (fun x => w (S x)) := by
    have h0 : v =ᵐ[(volume : Measure (Space d)).restrict univ] w := by
      simpa only [Measure.restrict_univ] using hv.ae_eq_mk
    have h := spatialAffine_ae_pull x₀ R hR O univ h0
    change ∀ᵐ x ∂(volume : Measure (Space d)), v (S x) = w (S x)
    simpa only [Set.preimage_univ, Measure.restrict_univ] using h
  rw [weightedTailNorm_congr_ae s hpre, weightedTailNorm_congr_ae s hv.ae_eq_mk]
  exact weightedTailNorm_spatialAffine_le hd s hs w hv.measurable_mk x₀ R hR O

/-- Affine rescaling produces an actual interaction lift with exactly the
rescaled function, for every real amplitude. Only the correction class in
subsequent variational arguments needs global Sobolev membership. -/
theorem exists_interactionLift_spatialAffine
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (a : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (u : Variational.InteractionLift d s D)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ∃ v : Variational.InteractionLift d s (spatialAffine x₀ R hR O ⁻¹' D),
      ∀ x, v x = a * u (spatialAffine x₀ R hR O x) := by
  let S := spatialAffine x₀ R hR O
  let f : Space d → ℝ := fun x => a * u (S x)
  have hu : AEMeasurable (u : Space d → ℝ) (volume : Measure (Space d)) := by
    simpa only [Measure.restrict_univ] using u.localEnergy.1
  have hlocal : MemLocalEnergy s (S ⁻¹' D) univ f := by
    simpa only [Set.preimage_univ] using
      MemLocalEnergy.comp_spatialAffine s a D univ hD MeasurableSet.univ
        (u : Space d → ℝ) u.localEnergy x₀ R hR O
  have htail : weightedTailNorm s (fun x => u (S x)) < ∞ :=
    (weightedTailNorm_spatialAffine_le_aemeasurable hd s hs u hu x₀ R hR O).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) u.tail)
  have hftail : weightedTailNorm s f < ∞ := by
    rw [weightedTailNorm_smul s a (fun x => u (S x))]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
  exact ⟨⟨f, hlocal, hftail⟩, fun _ => rfl⟩

end MathLeanDirichletHeatKernelBounds.Internal
