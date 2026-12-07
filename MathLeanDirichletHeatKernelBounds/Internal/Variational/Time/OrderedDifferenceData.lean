/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionEnergyL2
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionPublicPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails

/-! Physical data and genuine traces for differences with ordered exterior values.
The original difference need not have global L² or Hˢ membership. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem orderedDifference_sections_eq_mk {d : ℕ} {I : Set ℝ}
    {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d))))) :
    ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => hu.mk u (t, x)) := by
  simpa only [Filter.EventuallyEq, Measure.restrict_univ] using
    ae_slices_of_ae_spacetime_restrict (I := I) (D := univ) hu.ae_eq_mk

private theorem orderedDifference_sections_aemeasurable {d : ℕ} {I : Set ℝ}
    {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d))))) :
    ∀ᵐ t ∂volume.restrict I,
      AEMeasurable (fun x => u (t, x)) (volume : Measure (Space d)) := by
  filter_upwards [orderedDifference_sections_eq_mk hu] with t ht
  exact (hu.measurable_mk.comp
    (measurable_const.prodMk measurable_id)).aemeasurable.congr ht.symm

private theorem orderedDifference_tail_aemeasurable {d : ℕ} (s : ℝ)
    (I : Set ℝ) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d))))) :
    AEMeasurable (fun t => weightedTailNorm s (fun x => u (t, x)))
      (volume.restrict I) := by
  have hm := measurable_weightedTailNorm_time s hu.measurable_mk
  have heq : (fun t => weightedTailNorm s (fun x => u (t, x))) =ᵐ[
      volume.restrict I]
      (fun t => weightedTailNorm s (fun x => hu.mk u (t, x))) := by
    filter_upwards [orderedDifference_sections_eq_mk hu] with t ht
    exact weightedTailNorm_congr_ae s ht
  exact (hm.aemeasurable.mono_measure Measure.restrict_le_self).congr heq.symm

/-- The integrated weighted tail of a literal physical difference is bounded
by the sum of the original tails. -/
theorem integrated_weightedTailNorm_sub_le {d : ℕ} (s : ℝ) (I : Set ℝ)
    (u v : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d)))))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ (univ : Set (Space d))))) :
    (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x) - v (t, x))) ≤
      (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) +
        (∫⁻ t in I, weightedTailNorm s (fun x => v (t, x))) := by
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      weightedTailNorm s (fun x => u (t, x) - v (t, x)) ≤
        weightedTailNorm s (fun x => u (t, x)) +
          weightedTailNorm s (fun x => v (t, x)) := by
    filter_upwards [orderedDifference_sections_aemeasurable hu,
      orderedDifference_sections_aemeasurable hv] with t hut hvt
    have hneg : weightedTailNorm s (fun x => -v (t, x)) =
        weightedTailNorm s (fun x => v (t, x)) := by
      unfold weightedTailNorm
      apply lintegral_congr
      intro x
      simp only [abs_neg]
    simpa only [Pi.sub_apply, sub_eq_add_neg, hneg] using
      weightedTailNorm_add_le_ae s (w := fun x => -v (t, x)) hut
        (measurable_neg.comp_aemeasurable hvt)
  exact (lintegral_mono_ae hpoint).trans_eq
    (lintegral_add_left' (orderedDifference_tail_aemeasurable s I hu) _)

/-- Subtracting two physical functions with finite interaction energy and
ordered exterior values produces the data used by ordered time testing. -/
theorem orderedDifference_physicalData {d : ℕ} (s : ℝ) (I : Set ℝ)
    (D : Set (Space d)) (u v : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d)))))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ (univ : Set (Space d)))))
    (huL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hvL2 : MemLp v 2 (volume.restrict (I ×ˢ D)))
    (huEnergy : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u (t, x))) < (∞ : ℝ≥0∞))
    (hvEnergy : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => v (t, x))) < (∞ : ℝ≥0∞))
    (huTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < (∞ : ℝ≥0∞))
    (hvTail : (∫⁻ t in I, weightedTailNorm s (fun x => v (t, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] v) :
    AEStronglyMeasurable (fun z => u z - v z)
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) ∧
    MemLp (fun z => u z - v z) 2 (volume.restrict (I ×ˢ D)) ∧
    (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u (t, x) - v (t, x))) < (∞ : ℝ≥0∞) ∧
    (∫⁻ t in I, weightedTailNorm s
      (fun x => u (t, x) - v (t, x))) < (∞ : ℝ≥0∞) ∧
    (fun z => u z - v z) ≤ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 := by
  have hGu := memLp_spacetime_interaction_gagliardo s I D u hu huEnergy
  have hGv := memLp_spacetime_interaction_gagliardo s I D v hv hvEnergy
  have hGsub : MemLp (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x) - v (z.1, x)) z.2) 2
      (volume.restrict (I ×ˢ energyInteraction D univ)) := by
    have heq : (fun z : ℝ × Space d × Space d =>
        gagliardoDifference s (fun x => u (z.1, x) - v (z.1, x)) z.2) =
        (fun z => gagliardoDifference s (fun x => u (z.1, x)) z.2) -
          (fun z => gagliardoDifference s (fun x => v (z.1, x)) z.2) := by
      funext z
      simp only [Pi.sub_apply, gagliardoDifference, ← sub_div]
      congr 1
      ring
    rw [heq]
    exact hGu.sub hGv
  refine ⟨hu.sub hv, huL2.sub hvL2,
    integrated_fractionalEnergy_lt_top_of_memLp_gagliardo s I D
      (fun z => u z - v z) hGsub, ?_, ?_⟩
  · exact (integrated_weightedTailNorm_sub_le s I u v hu hv).trans_lt
      (ENNReal.add_lt_top.mpr ⟨huTail, hvTail⟩)
  · filter_upwards [hExterior] with z hz
    exact sub_nonpos.mpr hz

/-- Literal subtraction preserves continuous interior traces, including their
original values at both endpoints, and represents the physical difference. -/
theorem orderedDifference_trace {d : ℕ} {a b : ℝ} (D : Set (Space d))
    (u v : SpaceTime d → ℝ)
    (hu hv : ℝ → Lp ℝ 2 (volume.restrict D))
    (hucont : ContinuousOn hu (Icc a b)) (hvcont : ContinuousOn hv (Icc a b))
    (hutrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hu t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)))
    (hvtrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hv t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => v (t, x))) :
    ContinuousOn (fun t => hu t - hv t) (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        ((hu t - hv t : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) =ᵐ[
          volume.restrict D] (fun x => u (t, x) - v (t, x)) := by
  refine ⟨hucont.sub hvcont, ?_⟩
  filter_upwards [hutrace, hvtrace] with t hut hvt
  exact (Lp.coeFn_sub (hu t) (hv t)).trans (hut.sub hvt)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
