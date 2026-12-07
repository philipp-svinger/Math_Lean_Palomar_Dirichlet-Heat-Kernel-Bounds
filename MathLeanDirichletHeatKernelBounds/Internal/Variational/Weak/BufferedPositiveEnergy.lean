/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Full energy of the positive part from buffered local interaction data.
The original function need not have full interaction energy or global L² mass.
These spatial estimates do not assert a local time-chain rule. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- An a.e. zero-exterior representative recovers full L² and integrated energy
from buffered local interaction energy. No weak equation is required. -/
theorem zeroExterior_buffered_fullEnergy {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) {I : Set ℝ} {D U : Set (Space d)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u : SpaceTime d → ℝ)
    (hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞)
    (hz : u =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0) :
    MemLp u 2 (volume.restrict (I ×ˢ univ)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ := by
  classical
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let S : Set (SpaceTime d) := univ ×ˢ D
  have hS : MeasurableSet S := MeasurableSet.univ.prod hD.measurableSet
  have hμD : μ.restrict S = volume.restrict (I ×ˢ D) := by
    rw [Measure.restrict_restrict hS]
    congr 1
    ext z
    simp [S, and_comm]
  have hμDc : μ.restrict Sᶜ = volume.restrict (I ×ˢ Dᶜ) := by
    rw [Measure.restrict_restrict hS.compl]
    congr 1
    ext z
    simp [S, and_comm]
  let Φ : SpaceTime d → ℝ := S.indicator (hum.mk u)
  have hΦ : Measurable Φ := hum.measurable_mk.indicator hS
  have hz' : u =ᵐ[μ.restrict Sᶜ] 0 := by rwa [hμDc]
  have heq : u =ᵐ[μ] Φ := by
    filter_upwards [(indicator_ae_eq_of_restrict_compl_ae_eq_zero hS hz'),
      hum.ae_eq_mk] with z hi hm
    by_cases hzS : z ∈ S
    · simpa [Φ, hzS] using hm
    · simpa [Φ, hzS] using hi.symm
  have heqD : u =ᵐ[volume.restrict (I ×ˢ D)] Φ := by
    rw [← hμD]
    exact heq.filter_mono (ae_mono Measure.restrict_le_self)
  have hΦL2D : MemLp Φ 2 (volume.restrict (I ×ˢ D)) := hL2.ae_eq heqD
  have hΦzero : ∀ t x, x ∉ D → Φ (t, x) = 0 := by
    intro t x hx
    simp [Φ, S, hx]
  have hΦL2 : MemLp Φ 2 μ := by
    have hi := (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (hμD ▸ hΦL2D)
    have hid : S.indicator Φ = Φ := by
      simp only [Φ, Set.indicator_indicator, inter_self]
    rwa [hid] at hi
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => Φ (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hΦE : (∫⁻ t in I, fractionalEnergy s D U (fun x => Φ (t, x))) < ∞ := by
    convert hE using 1
    apply lintegral_congr_ae
    filter_upwards [hslices] with t ht
    exact (fractionalEnergy_congr_ae s D U ht).symm
  have hfull := zeroExterior_integratedEnergy hd hs hD hb hU hDU
    Φ hΦ hΦL2D hΦE hΦzero
  refine ⟨hΦL2.ae_eq heq.symm, ?_⟩
  convert hfull using 1
  apply lintegral_congr_ae
  filter_upwards [hslices] with t ht
  exact fractionalEnergy_congr_ae s univ univ ht

/-- Exterior nonpositivity makes the actual positive part a full-energy
zero-exterior function even when the original path has only buffered energy. -/
theorem positivePart_buffered_fullEnergy {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) {I : Set ℝ} {D U : Set (Space d)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u : SpaceTime d → ℝ)
    (hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞)
    (hExterior : u ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0) :
    MemLp (fun z => positivePart (u z)) 2 (volume.restrict (I ×ˢ univ)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => positivePart (u (t, x)))) < ∞ ∧
      (fun z => positivePart (u z)) =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
  have hpzero : (fun z => positivePart (u z)) =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    filter_upwards [hExterior] with z hz
    exact max_eq_right hz
  have hpL2 : MemLp (fun z => positivePart (u z)) 2
      (volume.restrict (I ×ˢ D)) :=
    positivePart_lipschitz.comp_memLp (by simp [positivePart]) hL2
  have hpmeas : AEStronglyMeasurable (fun z => positivePart (u z))
      (volume.restrict (I ×ˢ univ)) :=
    positivePart_lipschitz.continuous.comp_aestronglyMeasurable hum
  have hpE : (∫⁻ t in I, fractionalEnergy s D U
      (fun x => positivePart (u (t, x)))) < ∞ :=
    lt_of_le_of_lt (lintegral_mono (fun t =>
      fractionalEnergy_positivePart_le s D U (fun x => u (t, x)))) hE
  obtain ⟨hfullL2, hfullE⟩ := zeroExterior_buffered_fullEnergy hd hs hD hb hU hDU
    (fun z => positivePart (u z)) hpmeas hpL2 hpE hpzero
  exact ⟨hfullL2, hfullE, hpzero⟩

private theorem buffered_sections_eq_mk {d : ℕ} {I : Set ℝ}
    {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d))))) :
    ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => hu.mk u (t, x)) := by
  simpa only [Filter.EventuallyEq, Measure.restrict_univ] using
    ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk

private theorem buffered_energy_aemeasurable {d : ℕ} (s : ℝ)
    (I : Set ℝ) (D U : Set (Space d)) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d))))) :
    AEMeasurable (fun t => fractionalEnergy s D U (fun x => u (t, x)))
      (volume.restrict I) := by
  have hm : Measurable (fun t => fractionalEnergy s D U (fun x => hu.mk u (t, x))) := by
    unfold fractionalEnergy
    have hF : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((hu.mk u (z.1, z.2.1) - hu.mk u (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
      fun_prop
    exact hF.lintegral_prod_right
  apply (hm.aemeasurable.mono_measure Measure.restrict_le_self).congr
  filter_upwards [buffered_sections_eq_mk hu] with t ht
  exact fractionalEnergy_congr_ae s D U ht.symm

/-- Subtraction preserves the original buffered interaction class with the
quadratic bound, without imposing full energy on either original function. -/
theorem integrated_fractionalEnergy_sub_le {d : ℕ} (s : ℝ) (I : Set ℝ)
    (D U : Set (Space d)) (u v : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d)))))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ (univ : Set (Space d))))) :
    (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x) - v (t, x))) ≤
      2 * (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) +
        2 * (∫⁻ t in I, fractionalEnergy s D U (fun x => v (t, x))) := by
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s D U (fun x => u (t, x) - v (t, x)) ≤
        2 * fractionalEnergy s D U (fun x => u (t, x)) +
          2 * fractionalEnergy s D U (fun x => v (t, x)) := by
    filter_upwards [buffered_sections_eq_mk hu, buffered_sections_eq_mk hv] with t hut hvt
    have hum : AEMeasurable (fun x => u (t, x)) volume :=
      (hu.measurable_mk.comp
        (measurable_const.prodMk measurable_id)).aemeasurable.congr hut.symm
    have hvm : AEMeasurable (fun x => v (t, x)) volume :=
      (hv.measurable_mk.comp
        (measurable_const.prodMk measurable_id)).aemeasurable.congr hvt.symm
    have hneg : fractionalEnergy s D U (fun x => -v (t, x)) =
        fractionalEnergy s D U (fun x => v (t, x)) := by
      unfold fractionalEnergy
      apply lintegral_congr
      intro z
      congr 2
      ring
    simpa only [sub_eq_add_neg, hneg] using
      fractionalEnergy_add_le_ae s D U (w := fun x => -v (t, x)) hum
        (measurable_neg.comp_aemeasurable hvm)
  have hEu := buffered_energy_aemeasurable s I D U hu
  have hEv := buffered_energy_aemeasurable s I D U hv
  calc
    _ ≤ ∫⁻ t in I, 2 * fractionalEnergy s D U (fun x => u (t, x)) +
        2 * fractionalEnergy s D U (fun x => v (t, x)) := lintegral_mono_ae hpoint
    _ = _ := by
      rw [lintegral_add_left' (hEu.const_mul (2 : ℝ≥0∞)),
        lintegral_const_mul'' (2 : ℝ≥0∞) hEu,
        lintegral_const_mul'' (2 : ℝ≥0∞) hEv]

/-- The positive part of two ordered physical functions belongs to the full
energy class from their original buffered local energies. This supplies a
spatial comparison test, not the nonlinear time-approximation theorem. -/
theorem orderedDifference_buffered_positivePart_fullEnergy {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs : 0 < s) {I : Set ℝ} {D U : Set (Space d)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u v : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
    (huL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hvL2 : MemLp v 2 (volume.restrict (I ×ˢ D)))
    (huE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞)
    (hvE : (∫⁻ t in I, fractionalEnergy s D U (fun x => v (t, x))) < ∞)
    (hExterior : u ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] v) :
    MemLp (fun z => positivePart (u z - v z)) 2 (volume.restrict (I ×ˢ univ)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => positivePart (u (t, x) - v (t, x)))) < ∞ ∧
      (fun z => positivePart (u z - v z)) =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
  have hdiffE : (∫⁻ t in I, fractionalEnergy s D U
      (fun x => u (t, x) - v (t, x))) < ∞ :=
    (integrated_fractionalEnergy_sub_le s I D U u v hu hv).trans_lt
      (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num) huE, ENNReal.mul_lt_top (by norm_num) hvE⟩)
  have hdiffExterior : (fun z => u z - v z) ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    filter_upwards [hExterior] with z hz
    exact sub_nonpos.mpr hz
  exact positivePart_buffered_fullEnergy hd hs hD hb hU hDU
    (fun z => u z - v z) (hu.sub hv) (huL2.sub hvL2) hdiffE hdiffExterior

end MathLeanDirichletHeatKernelBounds.Internal.Variational
