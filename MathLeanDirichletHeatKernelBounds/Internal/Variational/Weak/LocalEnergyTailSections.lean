/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalZeroRegionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails

/-! Actual local energy and tail sections of an a.e.-measurable spacetime
function. The measurable version used in the proof is transported back. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal

/-- The original spacetime representative has finite local energy and weighted
tail on one common a.e. time set. -/
theorem localEnergy_tail_ae
    {d : ℕ} (s : ℝ) (I : Set ℝ) (D U : Set (Space d))
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞)
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞) :
    ∀ᵐ t ∂volume.restrict I,
      AEStronglyMeasurable (fun x => u (t, x)) volume ∧
      MemLp (fun x => u (t, x)) 2 (volume.restrict D) ∧
      fractionalEnergy s D U (fun x => u (t, x)) < ∞ ∧
      weightedTailNorm s (fun x => u (t, x)) < ∞ := by
  let V : SpaceTime d → ℝ := hu.mk u
  have hV : Measurable V := hu.measurable_mk
  have heq : u =ᵐ[volume.restrict (I ×ˢ univ)] V := hu.ae_eq_mk
  have hsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ D)) := hL2.ae_eq
    (heq.filter_mono (ae_mono (Measure.restrict_mono
      (prod_mono_right (subset_univ D)) le_rfl)))
  have hL2sec : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => V (t, x)) 2 (volume.restrict D) := by
    have hi := hVL2.integrable_sq
    rw [spacetime_restrict_eq_prod] at hi
    filter_upwards [hi.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq
      ((hV.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr ht
  have hEm : Measurable (fun t => fractionalEnergy s D U (fun x => V (t, x))) := by
    unfold fractionalEnergy
    have hm : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by fun_prop
    exact hm.lintegral_prod_right
  have hEEq : (fun t => fractionalEnergy s D U (fun x => V (t, x))) =ᵐ[
      volume.restrict I] (fun t => fractionalEnergy s D U (fun x => u (t, x))) := by
    filter_upwards [hsec] with t ht
    exact fractionalEnergy_congr_ae s D U ht.symm
  have hTEq : (fun t => weightedTailNorm s (fun x => V (t, x))) =ᵐ[
      volume.restrict I] (fun t => weightedTailNorm s (fun x => u (t, x))) := by
    filter_upwards [hsec] with t ht
    exact weightedTailNorm_congr_ae s ht.symm
  have hVE : (∫⁻ t in I, fractionalEnergy s D U (fun x => V (t, x))) < ∞ := by
    rw [lintegral_congr_ae hEEq]
    exact hE
  have hVT : (∫⁻ t in I, weightedTailNorm s (fun x => V (t, x))) < ∞ := by
    rw [lintegral_congr_ae hTEq]
    exact hTail
  filter_upwards [hsec, hL2sec, ae_lt_top hEm hVE.ne,
    ae_lt_top (measurable_weightedTailNorm_time s hV) hVT.ne] with t ht hLt hEt hTt
  refine ⟨((hV.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).congr
      ht.symm, hLt.ae_eq (ae_restrict_of_ae ht.symm), ?_, ?_⟩
  · rw [fractionalEnergy_congr_ae s D U ht]
    exact hEt
  · rw [weightedTailNorm_congr_ae s ht]
    exact hTt

/-- Local zero exterior and the actual buffered energy yield regional energy
and the separated tail hypotheses for the original sections. -/
theorem localZero_regionalEnergy_tail_ae
    {d : ℕ} (s : ℝ) (I : Set ℝ) (D N U Ω : Set (Space d))
    (hD : MeasurableSet D) (hN : MeasurableSet N)
    (hNU : N ⊆ U) (hΩN : Ω ∩ N ⊆ D)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞)
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[volume.restrict (I ×ˢ (N \ Ω))] 0) :
    ∀ᵐ t ∂volume.restrict I,
      MemLocalEnergy s N N (fun x => u (t, x)) ∧
      AEMeasurable (fun x => u (t, x)) (volume.restrict Nᶜ) ∧
      weightedTailNorm s (fun x => u (t, x)) < ∞ := by
  have hz := ae_slices_of_ae_spacetime_restrict hzero
  filter_upwards [localEnergy_tail_ae s I D U u hu hL2 hE hTail, hz]
    with t ht hzt
  have hND : N \ D ⊆ N \ Ω := by
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 (hΩN ⟨hxΩ, hx.1⟩)⟩
  have hztD := hzt.filter_mono (ae_mono (Measure.restrict_mono hND le_rfl))
  exact ⟨memLocalEnergy_of_localZero_interaction_finite s D N U hD hN hNU
    (fun x => u (t, x)) ht.1.restrict ht.2.1 ht.2.2.1 hztD,
    ht.1.aemeasurable.restrict, ht.2.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
