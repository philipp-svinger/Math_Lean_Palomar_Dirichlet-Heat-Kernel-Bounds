/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConcreteSolutions
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorTraceRepresentative

/-! A concrete representative for an energy correction plus exterior data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem affineRepresentative_section_aemeasurable
    {d : ℕ} {a b : ℝ} (v : SpaceTime d → ℝ)
    (hv : AEStronglyMeasurable v
      (volume.restrict (Ioo a b ×ˢ (Set.univ : Set (Space d))))) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      AEMeasurable (fun x => v (t, x)) (volume : Measure (Space d)) := by
  have hv' : Measurable (hv.mk v) := hv.measurable_mk
  have hslice := ae_slices_of_ae_spacetime_restrict
    (I := Ioo a b) (D := Set.univ) hv.ae_eq_mk
  filter_upwards [hslice] with t ht
  have ht' : (fun x => v (t, x)) =ᵐ[volume]
      (fun x => hv.mk v (t, x)) := by
    simpa only [Filter.EventuallyEq, Measure.restrict_univ] using ht
  exact (hv'.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr ht'.symm

private theorem affineRepresentative_measurable_fractionalEnergy_time
    {d : ℕ} (s : ℝ) (D U : Set (Space d))
    {v : SpaceTime d → ℝ} (hv : Measurable v) :
    Measurable (fun t => fractionalEnergy s D U (fun x => v (t, x))) := by
  let A := energyInteraction D U
  have hv₁ : Measurable
      (fun z : ℝ × (Space d × Space d) => v (z.1, z.2.1)) :=
    hv.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hv₂ : Measurable
      (fun z : ℝ × (Space d × Space d) => v (z.1, z.2.2)) :=
    hv.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hinner : Measurable
      (fun z : ℝ × (Space d × Space d) =>
        ENNReal.ofReal (((v (z.1, z.2.1) - v (z.1, z.2.2)) ^ 2) /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
    fun_prop
  have h := Measurable.lintegral_prod_right'
    (ν := (volume : Measure (Space d × Space d)).restrict A) hinner
  change Measurable (fun t => ∫⁻ z in A,
    ENNReal.ofReal (((v (t, z.1) - v (t, z.2)) ^ 2) /
      ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))) at h
  exact h

private theorem affineRepresentative_time_aemeasurable
    {d : ℕ} {I : Set ℝ} {v : SpaceTime d → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
    (F : (Space d → ℝ) → ℝ≥0∞)
    (hm : ∀ V : SpaceTime d → ℝ, Measurable V → Measurable (fun t => F (fun x => V (t, x))))
    (hc : ∀ u w : Space d → ℝ, u =ᵐ[volume] w → F u = F w) :
    AEMeasurable (fun t => F (fun x => v (t, x))) (volume.restrict I) := by
  refine (hm (hv.mk v) hv.measurable_mk).aemeasurable.congr ?_
  have h := ae_slices_of_ae_spacetime_restrict (I := I) (D := univ) hv.ae_eq_mk
  filter_upwards [h] with t ht
  exact (hc _ _ (by simpa only [Measure.restrict_univ, EventuallyEq] using ht)).symm

/-- Add a measurable exterior lift to a zero-exterior energy correction. The combined
representative agrees with the lift pointwise outside the domain and has the sum trace at every
interior time. -/
theorem affine_exterior_energy_spacetime_representative
    {d : ℕ} {s a b : ℝ}
    (hs : 0 ≤ (d : ℝ) + 2 * s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (hbD : Bornology.IsBounded D)
    (W : ℝ → HsZero d s D)
    (hW : MemLp W 2 (volume.restrict (Ioo a b)))
    (hWtrace : ℝ → Lp ℝ 2 (volume.restrict D))
    (hWcontinuous : ContinuousOn hWtrace (Icc a b))
    (hWae : hWtrace =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D (W t)))
    (originalg : SpaceTime d → ℝ)
    (hg : AEStronglyMeasurable originalg
      (volume.restrict (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hgtrace : ℝ → Lp ℝ 2 (volume.restrict D))
    (hgcontinuous : ContinuousOn hgtrace (Icc a b))
    (hgsections : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hgtrace t : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => originalg (t, x)))
    (hgenergy : (∫⁻ t in Ioo a b,
      fractionalEnergy s D univ (fun x => originalg (t, x))) < ∞)
    (hgtail : (∫⁻ t in Ioo a b,
      weightedTailNorm s (fun x => originalg (t, x))) < ∞) :
    ∃ u : SpaceTime d → ℝ,
      AEStronglyMeasurable u
        (volume.restrict (Ioo a b ×ˢ (Set.univ : Set (Space d)))) ∧
      (∀ t x, x ∉ D → u (t, x) = originalg (t, x)) ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = hWtrace t + hgtrace t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (fun x => u (t, x) - originalg (t, x)) =ᵐ[volume]
          (Hs.toL2 s (W t : Hs d s) : Space d → ℝ)) ∧
      mixedLpNorm ∞ 2 (Ioo a b) D u < ∞ ∧
      mixedLpNorm 2 2 (Ioo a b) D u < ∞ ∧
      (∫⁻ t in Ioo a b,
        fractionalEnergy s D univ (fun x => u (t, x))) < ∞ ∧
      (∫⁻ t in Ioo a b,
        weightedTailNorm s (fun x => u (t, x))) < ∞ := by
  classical
  let I : Set ℝ := Ioo a b
  let htotal : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => hWtrace t + hgtrace t
  have htotal_continuous : ContinuousOn htotal (Icc a b) :=
    hWcontinuous.add hgcontinuous
  have hW_hs : MemLp (fun t => (W t : Hs d s)) 2 (volume.restrict I) :=
    hW.of_le
      (continuous_subtypeVal.comp_aestronglyMeasurable hW.aestronglyMeasurable)
      (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨psi, hpsi_meas, hpsi_zero, hpsi_sections, _⟩ :=
    ConcreteSolutions.energy_path_spacetime_representative
      D hD W hW hWtrace hWcontinuous hWae
  obtain ⟨gtilde, hgtilde_meas, hgtilde_eq, hgtilde_outside, hgtilde_sections⟩ :=
    continuousL2_exterior_spacetime_representative
      D hD originalg hg hgtrace hgcontinuous hgsections
  let u : SpaceTime d → ℝ := fun z => psi z + gtilde z
  have hsections : ∀ t,
      ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = htotal t := by
    intro t
    obtain ⟨hmψ, hψt⟩ := hpsi_sections t
    obtain ⟨hmg, hgt⟩ := hgtilde_sections t
    refine ⟨hmψ.add hmg, ?_⟩
    calc
      (hmψ.add hmg).toLp (fun x => u (t, x)) =
          hmψ.toLp (fun x => psi (t, x)) + hmg.toLp (fun x => gtilde (t, x)) := by
        apply Lp.ext
        filter_upwards [(hmψ.add hmg).coeFn_toLp,
          Lp.coeFn_add (hmψ.toLp (fun x => psi (t, x)))
            (hmg.toLp (fun x => gtilde (t, x))), hmψ.coeFn_toLp, hmg.coeFn_toLp]
          with x hl hr hψ hg
        change _ = _ at hl hr
        calc
          _ = psi (t, x) + gtilde (t, x) := hl
          _ = hmψ.toLp (fun x => psi (t, x)) x +
              hmg.toLp (fun x => gtilde (t, x)) x := congrArg₂ (· + ·) hψ.symm hg.symm
          _ = _ := hr.symm
      _ = hWtrace t + hgtrace t := by rw [hψt, hgt]
  have hpsi_rep := energyRepresentative_ae_energySections
    D hD W psi hWtrace hWae hpsi_zero
    (fun t _ => hpsi_sections t)
  have hpsi_integratedEnergy :=
    (energyRepresentative_integratedEnergy
      (fun t => (W t : Hs d s)) hW_hs psi hpsi_meas hpsi_rep).2
  have hgtilde_slices : ∀ᵐ t ∂volume.restrict I,
      (fun x => gtilde (t, x)) =ᵐ[volume]
        (fun x => originalg (t, x)) := by
    simpa only [I, Filter.EventuallyEq, Measure.restrict_univ] using
      (ae_slices_of_ae_spacetime_restrict
        (I := Ioo a b) (D := Set.univ) hgtilde_eq)
  have hgtilde_energy_eq :
      (fun t => fractionalEnergy s D univ (fun x => gtilde (t, x))) =ᵐ[
        volume.restrict I]
      (fun t => fractionalEnergy s D univ (fun x => originalg (t, x))) := by
    exact hgtilde_slices.mono fun _ => fractionalEnergy_congr_ae s D univ
  have hgtilde_integratedEnergy :
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => gtilde (t, x))) < ∞ := by
    rw [lintegral_congr_ae hgtilde_energy_eq]
    simpa only [I] using hgenergy
  have hpsi_energy_D :
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => psi (t, x))) < ∞ := by
    apply lt_of_le_of_lt ?_ hpsi_integratedEnergy
    apply lintegral_mono
    intro t
    exact fractionalEnergy_mono s (fun x => psi (t, x)) (subset_univ D) Subset.rfl
  have hpsi_slices_aemeas :=
    affineRepresentative_section_aemeasurable psi hpsi_meas
  have hgtilde_slices_aemeas :=
    affineRepresentative_section_aemeasurable gtilde hgtilde_meas
  have henergy_pointwise : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s D univ (fun x => u (t, x)) ≤
        2 * fractionalEnergy s D univ (fun x => psi (t, x)) +
          2 * fractionalEnergy s D univ (fun x => gtilde (t, x)) := by
    filter_upwards [hpsi_slices_aemeas, hgtilde_slices_aemeas] with t hψ hgt
    change fractionalEnergy s D univ
        (fun x => psi (t, x) + gtilde (t, x)) ≤ _
    exact fractionalEnergy_add_le_ae s D univ hψ hgt
  have hfEnergy {v : SpaceTime d → ℝ} (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ))) :
      AEMeasurable (fun t => fractionalEnergy s D univ (fun x => v (t, x))) (volume.restrict I) :=
    affineRepresentative_time_aemeasurable hv (fractionalEnergy s D univ)
      (fun _ => affineRepresentative_measurable_fractionalEnergy_time s D univ)
      (fun _ _ => fractionalEnergy_congr_ae s D univ)
  have hpsi_energy_aemeas := hfEnergy hpsi_meas
  have hgtilde_energy_aemeas := hfEnergy hgtilde_meas
  have henergy_bound :
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) ≤
        2 * (∫⁻ t in I, fractionalEnergy s D univ (fun x => psi (t, x))) +
          2 * (∫⁻ t in I, fractionalEnergy s D univ (fun x => gtilde (t, x))) := by
    calc
      _ ≤ ∫⁻ t in I,
          2 * fractionalEnergy s D univ (fun x => psi (t, x)) +
            2 * fractionalEnergy s D univ (fun x => gtilde (t, x)) :=
        lintegral_mono_ae henergy_pointwise
      _ = _ := by
        rw [lintegral_add_left' (hpsi_energy_aemeas.const_mul (2 : ℝ≥0∞)),
          lintegral_const_mul'' (2 : ℝ≥0∞) hpsi_energy_aemeas,
          lintegral_const_mul'' (2 : ℝ≥0∞) hgtilde_energy_aemeas]
  have henergy :
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) < ∞ := by
    apply lt_of_le_of_lt henergy_bound
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hpsi_energy_D,
       ENNReal.mul_lt_top (by norm_num) hgtilde_integratedEnergy⟩
  have hu_meas : AEStronglyMeasurable u
      (volume.restrict (Ioo a b ×ˢ (Set.univ : Set (Space d)))) := by
    dsimp [u]
    exact hpsi_meas.add hgtilde_meas
  have hu_outside : ∀ t x, x ∉ D → u (t, x) = originalg (t, x) := by
    intro t x hx
    simp [u, hpsi_zero t x hx, hgtilde_outside t x hx]
  have htotal_sections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = htotal t := by
    intro t ht
    exact hsections t
  have hmixed := energyRepresentative_mixedNorms D u htotal htotal_continuous
    htotal_sections
  have hpsi_tail := energyRepresentative_weightedTail
    hs D hD hbD psi hWtrace hWcontinuous hpsi_zero
    (fun t _ => hpsi_sections t)
  have hgtilde_tail_eq :
      (fun t => weightedTailNorm s (fun x => gtilde (t, x))) =ᵐ[
        volume.restrict I]
      (fun t => weightedTailNorm s (fun x => originalg (t, x))) := by
    exact hgtilde_slices.mono fun _ => weightedTailNorm_congr_ae s
  have hgtilde_tail :
      (∫⁻ t in I, weightedTailNorm s (fun x => gtilde (t, x))) < ∞ := by
    rw [lintegral_congr_ae hgtilde_tail_eq]
    simpa only [I] using hgtail
  have hpsi_tail_aemeas := affineRepresentative_time_aemeasurable hpsi_meas
    (weightedTailNorm s) (fun _ => measurable_weightedTailNorm_time s)
    (fun _ _ => weightedTailNorm_congr_ae s)
  have htail_pointwise : ∀ᵐ t ∂volume.restrict I,
      weightedTailNorm s (fun x => u (t, x)) ≤
        weightedTailNorm s (fun x => psi (t, x)) +
          weightedTailNorm s (fun x => gtilde (t, x)) := by
    filter_upwards [hpsi_slices_aemeas, hgtilde_slices_aemeas] with t hψ hgt
    change weightedTailNorm s (fun x => psi (t, x) + gtilde (t, x)) ≤ _
    exact weightedTailNorm_add_le_ae s hψ hgt
  have htail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ := by
    have hl := lintegral_mono_ae htail_pointwise
    rw [lintegral_add_left' hpsi_tail_aemeas] at hl
    exact hl.trans_lt (ENNReal.add_lt_top.mpr ⟨hpsi_tail.2, hgtilde_tail⟩)
  have hsubtract : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x) - originalg (t, x)) =ᵐ[volume]
        (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) := by
    filter_upwards [hgtilde_slices, hpsi_rep] with t ht hrep
    filter_upwards [ht, hrep] with x hx hr
    simp [u, hx, hr]
  refine ⟨u, hu_meas, hu_outside, ?_, hsubtract,
    hmixed.1, hmixed.2, ?_, htail⟩
  · intro t
    obtain ⟨hm, he⟩ := hsections t
    exact ⟨hm, by simpa only [I, htotal] using he⟩
  · simpa only [I] using henergy

end MathLeanDirichletHeatKernelBounds.Internal.Variational
