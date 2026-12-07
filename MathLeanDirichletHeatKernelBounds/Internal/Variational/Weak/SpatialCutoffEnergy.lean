/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalZeroRegionalEnergy

/-! Spatial sections of a localized zero-exterior energy function.

This module reduces actual local interaction energy to regional energy and
constructs the spatially localized zero-exterior Hˢ representative at almost
every time. The time-integrated cutoff-energy estimate and the resulting
Bochner L² path remain open here.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem ballCutoff_mul_zero_ae_outside
    {d : ℕ} (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (v : Space d → ℝ)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict
        (Metric.ball x₀ (2 * R) \ Ω)] 0) :
    (fun x => ballCutoff x₀ R hR x * v x) =ᵐ[
      (volume : Measure (Space d)).restrict
        (Ω ∩ Metric.ball x₀ R)ᶜ] 0 := by
  let N : Set (Space d) := Metric.ball x₀ (2 * R)
  let B : Set (Space d) := Metric.ball x₀ (3 * R / 4)
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let η : Space d → ℝ := ballCutoff x₀ R hR
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hE : MeasurableSet (N \ Ω) := hN.diff hΩ
  have hD : MeasurableSet D := hΩ.inter Metric.isOpen_ball.measurableSet
  have hcond : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∈ N \ Ω → v x = 0 :=
    (ae_restrict_iff' (μ := (volume : Measure (Space d))) hE).1 hzero
  have hcondD : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      x ∈ N \ Ω → v x = 0 :=
    hcond.filter_mono (ae_mono Measure.restrict_le_self)
  have hsupport : Function.support η ⊆ B := by
    dsimp [η, B]
    exact (ballCutoff_support x₀ R hR).subset
  filter_upwards [ae_restrict_mem hD.compl, hcondD] with x hxD hxcond
  by_cases hη : η x = 0
  · change η x * v x = 0
    rw [hη, zero_mul]
  · have hxB : x ∈ B := by
      by_contra hxB
      have hxη : η x = 0 := by
        by_contra hxη
        exact hxB (hsupport (Function.mem_support.mpr hxη))
      exact hη hxη
    have hxR : x ∈ Metric.ball x₀ R := by
      change dist x x₀ < R
      have hxB' : dist x x₀ < 3 * R / 4 := hxB
      linarith
    have hxOmega : x ∉ Ω := by
      intro hxOmega
      exact hxD ⟨hxOmega, hxR⟩
    have hxN : x ∈ N := by
      change dist x x₀ < 2 * R
      have hxB' : dist x x₀ < 3 * R / 4 := hxB
      linarith
    have hxzero := hxcond ⟨hxN, hxOmega⟩
    simp [hxzero]

/-- Local zero exterior data transfers the actual integrated interaction
energy on `D × U` to the regional energy on any measurable `N ⊆ U`.
The input and output use the same spacetime representative. -/
theorem fractionalEnergy_localZero_spacetime_le_interaction
    {d : ℕ} {s : ℝ} {I : Set ℝ} {D N U : Set (Space d)}
    (hD : MeasurableSet D) (hN : MeasurableSet N)
    (_hU : MeasurableSet U) (hNU : N ⊆ U)
    (u : SpaceTime d → ℝ)
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (N \ D))] 0) :
    (∫⁻ t in I, fractionalEnergy s N N (fun x => u (t, x))) ≤
      ∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x)) := by
  have hslices := ae_slices_of_ae_spacetime_restrict hzero
  apply lintegral_mono_ae
  filter_upwards [hslices] with t ht
  exact fractionalEnergy_localZero_regional_le_interaction
    s D N U hD hN hNU (fun x => u (t, x)) ht

/-- From the original local L² and integrated interaction-energy data, the
ball cutoff has an actual zero-exterior spatial Hˢ representative for almost
every time. This is the spatial section step; it does not assume global Hˢ
regularity of the original function. -/
theorem ae_ballCutoff_spatial_HsZero_of_localZero
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {I : Set ℝ} {D₀ U Ω : Set (Space d)}
    (hD₀ : MeasurableSet D₀) (_hU : MeasurableSet U)
    (hΩ : MeasurableSet Ω) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (hNU : Metric.ball x₀ (2 * R) ⊆ U)
    (hΩN : Ω ∩ Metric.ball x₀ (2 * R) ⊆ D₀)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (hL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D₀)))
    (hE : (∫⁻ t in I,
      fractionalEnergy s D₀ U (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Metric.ball x₀ (2 * R) \ Ω))] 0) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∃ v : HsZero d s (Ω ∩ Metric.ball x₀ R),
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => ballCutoff x₀ R hR x * u (t, x)) := by
  let V : SpaceTime d → ℝ := hu.mk u
  have hV : Measurable V := hu.measurable_mk
  have heq : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ)] V := hu.ae_eq_mk
  have hleD₀ : (volume : Measure (SpaceTime d)).restrict (I ×ˢ D₀) ≤
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ) :=
    Measure.restrict_mono (prod_mono_right (subset_univ D₀)) le_rfl
  have heqD₀ := heq.filter_mono (ae_mono hleD₀)
  have hVL2 : MemLp V 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D₀)) := hL2.ae_eq heqD₀
  have hslices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have henergyEq :
      (∫⁻ t in I, fractionalEnergy s D₀ U (fun x => V (t, x))) =
        ∫⁻ t in I, fractionalEnergy s D₀ U (fun x => u (t, x)) := by
    apply lintegral_congr_ae
    filter_upwards [hslices] with t ht
    exact fractionalEnergy_congr_ae s D₀ U ht.symm
  have hVE : (∫⁻ t in I,
      fractionalEnergy s D₀ U (fun x => V (t, x))) < ∞ := by
    rw [henergyEq]
    exact hE
  have hzeroV : V =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Metric.ball x₀ (2 * R) \ Ω))] 0 := by
    have hleZ : (volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Metric.ball x₀ (2 * R) \ Ω)) ≤
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ) :=
      Measure.restrict_mono
        (prod_mono_right (subset_univ (Metric.ball x₀ (2 * R) \ Ω))) le_rfl
    exact (heq.filter_mono (ae_mono hleZ)).symm.trans hzero
  have hzeroSlices := ae_slices_of_ae_spacetime_restrict hzeroV
  have hL2Slices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      MemLp (fun x => V (t, x)) 2
        ((volume : Measure (Space d)).restrict D₀) := by
    have hi := hVL2.integrable_sq
    rw [spacetime_restrict_eq_prod] at hi
    filter_upwards [hi.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq
      ((hV.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr ht
  have hEmeas : Measurable (fun t : ℝ =>
      fractionalEnergy s D₀ U (fun x => V (t, x))) := by
    unfold fractionalEnergy
    have hF : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
      fun_prop
    exact hF.lintegral_prod_right
  have hEfinite : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      fractionalEnergy s D₀ U (fun x => V (t, x)) < ∞ :=
    ae_lt_top hEmeas hVE.ne
  have hN : MeasurableSet (Metric.ball x₀ (2 * R)) :=
    Metric.isOpen_ball.measurableSet
  have hD : MeasurableSet (Ω ∩ Metric.ball x₀ R) :=
    hΩ.inter Metric.isOpen_ball.measurableSet
  filter_upwards [hL2Slices, hEfinite, hzeroSlices, hslices]
      with t htL2 htE htzero hturep
  have hzeroND₀ : (fun x => V (t, x)) =ᵐ[
      (volume : Measure (Space d)).restrict
        (Metric.ball x₀ (2 * R) \ D₀)] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset
      (show Metric.ball x₀ (2 * R) \ D₀ ⊆
        Metric.ball x₀ (2 * R) \ Ω from ?_) htzero
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxΩ
    exact hx.2 (hΩN ⟨hxΩ, hx.1⟩)
  have hlocal : MemLocalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) (fun x => V (t, x)) :=
    memLocalEnergy_of_localZero_interaction_finite
      s D₀ (Metric.ball x₀ (2 * R)) U hD₀ hN hNU
      (fun x => V (t, x))
      ((hV.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
      htL2 htE hzeroND₀
  have hcutoffHs : MemHs s
      (fun x => ballCutoff x₀ R hR x * V (t, x)) :=
    hlocal.mul_cutoff_memHs hd hs0 hs1 x₀ R hR
  have hcutoffZero := ballCutoff_mul_zero_ae_outside
    x₀ hR Ω hΩ (fun x => V (t, x)) htzero
  refine ⟨HsZero.ofMemHs s (Ω ∩ Metric.ball x₀ R)
      (fun x => ballCutoff x₀ R hR x * V (t, x)) hcutoffHs hcutoffZero, ?_⟩
  have hrepV := Hs.ofMemHs_ae s
    (fun x => ballCutoff x₀ R hR x * V (t, x)) hcutoffHs
  have hmul : (fun x => ballCutoff x₀ R hR x * V (t, x)) =ᵐ[volume]
      (fun x => ballCutoff x₀ R hR x * u (t, x)) := by
    filter_upwards [hturep] with x hx
    rw [← hx]
  exact hrepV.trans hmul

end MathLeanDirichletHeatKernelBounds.Internal.Variational
