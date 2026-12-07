/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import Mathlib.MeasureTheory.Integral.Prod

/-! Section and product integrals for time-dependent frozen-kernel comparisons. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

variable {d : ℕ}

private theorem frozenKernel_fractionalEnergy_time_aemeasurable
    (s : ℝ) (I : Set ℝ) (D U : Set (Space d)) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    AEMeasurable (fun t => fractionalEnergy s D U (fun x => u (t, x)))
      ((volume : Measure ℝ).restrict I) := by
  let V : SpaceTime d → ℝ := hu.mk u
  have hV : Measurable V := hu.measurable_mk
  have hsection : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have hmeas : Measurable (fun t : ℝ =>
      fractionalEnergy s D U (fun x => V (t, x))) := by
    exact measurable_fractionalEnergy_time s D U hV
  have hcongr : (fun t : ℝ => fractionalEnergy s D U (fun x => u (t, x))) =ᵐ[
      (volume : Measure ℝ).restrict I]
      (fun t => fractionalEnergy s D U (fun x => V (t, x))) := by
    filter_upwards [hsection] with t ht
    exact fractionalEnergy_congr_ae s D U ht
  exact (hmeas.aemeasurable.mono_measure Measure.restrict_le_self).congr hcongr.symm

/-- The real fractional-energy density is integrable on its actual
time carrier whenever its extended integral is finite. -/
theorem frozenKernel_fractionalEnergy_time_integrable
    (s : ℝ) (I : Set ℝ) (D U : Set (Space d)) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hFin : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞) :
    let E (t : ℝ) := (fractionalEnergy s D U (fun x => u (t, x))).toReal
    Integrable E (volume.restrict I) ∧
      (∫ t in I, E t) = (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))).toReal := by
  intro E
  have hm := frozenKernel_fractionalEnergy_time_aemeasurable s I D U u hu
  exact ⟨integrable_toReal_of_lintegral_ne_top hm hFin.ne,
    integral_toReal hm (ae_lt_top' hm hFin.ne)⟩

/-- Both coordinates of a spacetime function are a.e. measurable on any
restricted spatial pair carrier over the same time interval. -/
theorem frozenKernel_timePair_coordinates
    (I : Set ℝ) (P : Set (Space d × Space d)) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ))) :
    let μ := (volume.restrict I).prod ((volume : Measure (Space d × Space d)).restrict P)
    AEStronglyMeasurable (fun z : ℝ × (Space d × Space d) => u (z.1, z.2.1)) μ ∧
      AEStronglyMeasurable (fun z : ℝ × (Space d × Space d) => u (z.1, z.2.2)) μ := by
  intro μ
  let v := hu.mk u
  have hup : ∀ᵐ z ∂(volume.restrict I).prod
      ((volume : Measure (Space d)).prod (volume : Measure (Space d))),
      u (z.1, z.2.1) = v (z.1, z.2.1) ∧ u (z.1, z.2.2) = v (z.1, z.2.2) := by
    have h := ae_spacetime_pair_of_ae_spacetime_restrict I hu.ae_eq_mk
    simpa only [spacetime_pair_volume_eq_prod, ← Measure.prod_restrict I Set.univ,
      Measure.restrict_univ] using h
  have hsub : (volume : Measure (Space d × Space d)).restrict P ≤
      (volume : Measure (Space d)).prod volume := by
    rw [← space_pair_volume_eq_prod]
    exact Measure.restrict_le_self
  have hPair : ∀ᵐ z ∂μ,
      u (z.1, z.2.1) = v (z.1, z.2.1) ∧ u (z.1, z.2.2) = v (z.1, z.2.2) :=
    ae_mono (Measure.prod_mono le_rfl hsub) hup
  have h1 : Measurable (fun z : ℝ × (Space d × Space d) => v (z.1, z.2.1)) :=
    hu.measurable_mk.comp (measurable_fst.prodMk (measurable_snd.fst))
  have h2 : Measurable (fun z : ℝ × (Space d × Space d) => v (z.1, z.2.2)) :=
    hu.measurable_mk.comp (measurable_fst.prodMk (measurable_snd.snd))
  exact ⟨h1.aestronglyMeasurable.congr (hPair.mono fun _ hz => hz.1.symm),
    h2.aestronglyMeasurable.congr (hPair.mono fun _ hz => hz.2.symm)⟩

/-- A finite ordinary top tail gives a bound for the real tail on
almost every time section. -/
theorem frozenKernel_ordinary_tail_sections
    (I : Set ℝ) (s R : ℝ) (x₀ : Space d) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hTail : tailTimeNorm ∞ I s R x₀ u < ∞) :
    ∀ᵐ t ∂volume.restrict I, tail s R x₀ u t < ∞ ∧
      (tail s R x₀ u t).toReal ≤ (tailTimeNorm ∞ I s R x₀ u).toReal := by
  obtain ⟨hT0, hT⟩ := ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top I s R x₀ u hu hTail
  filter_upwards [hT] with t ht
  exact ⟨ht.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal hT0)⟩

/-- Integrate a nonnegative spatial pairing against its integrable
time envelope. -/
theorem frozenKernel_integrable_prod_of_section_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (F : X × Y → ℝ) (hF : AEStronglyMeasurable F (μ.prod ν)) (hF0 : ∀ z, 0 ≤ F z)
    {c : ℝ} (hc : 1 ≤ c) {A : X → ℝ} (hA : Integrable A μ)
    (hSlice : ∀ᵐ t ∂μ, Integrable (fun z => F (t, z)) ν ∧
      c * (∫ z, F (t, z) ∂ν) ≤ A t) :
    Integrable F (μ.prod ν) ∧ c * (∫ z, F z ∂μ.prod ν) ≤ ∫ t, A t ∂μ := by
  let g (t : X) := ∫ z, F (t, z) ∂ν
  have hg0 (t : X) : 0 ≤ g t := integral_nonneg fun z => hF0 (t, z)
  have hgInt : Integrable g μ := by
    apply Integrable.mono' hA hF.integral_prod_right'
    filter_upwards [hSlice] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 t)]
    exact (le_mul_of_one_le_left (hg0 t) hc).trans ht.2
  have hFInt : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hF).2
    refine ⟨hSlice.mono fun _ h => h.1, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hF0 _), g] using hgInt
  refine ⟨hFInt, ?_⟩
  rw [integral_prod F hFInt, ← integral_const_mul]
  exact integral_mono_ae (hgInt.const_mul c) hA (hSlice.mono fun _ ht => ht.2)

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
end
