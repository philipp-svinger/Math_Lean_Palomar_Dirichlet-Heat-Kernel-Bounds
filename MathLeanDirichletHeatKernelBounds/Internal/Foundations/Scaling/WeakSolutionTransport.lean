/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakTestScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Transport of the data clauses of the public weak-solution predicate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

/-- A space-time null set remains null when either independent spatial
coordinate is sampled in a space-time triple. -/
theorem ae_spacetime_pair_of_ae_spacetime_restrict (I : Set ℝ)
    {u v : SpaceTime d → ℝ}
    (h : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] v) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Space d × Space d)).restrict
      (I ×ˢ Set.univ),
      u (z.1, z.2.1) = v (z.1, z.2.1) ∧
        u (z.1, z.2.2) = v (z.1, z.2.2) := by
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d))
  have h0 : ∀ᵐ z ∂μ.prod ν, u z = v z := by
    change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ), u z = v z at h
    simpa only [μ, ν, spacetime_restrict_eq_prod, Measure.restrict_univ] using h
  have ha : ∀ᵐ z ∂(μ.prod ν).prod ν, u z.1 = v z.1 :=
    Measure.quasiMeasurePreserving_fst.ae h0
  have hassoc := MeasureTheory.measurePreserving_prodAssoc μ ν ν
  have hx : ∀ᵐ z ∂μ.prod (ν.prod ν),
      u (z.1, z.2.1) = v (z.1, z.2.1) := by
    simpa [MeasurableEquiv.prodAssoc] using
      (hassoc.symm MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae ha
  have hswap : MeasurePreserving (fun z : ℝ × Space d × Space d =>
      (z.1, z.2.swap)) (μ.prod (ν.prod ν)) (μ.prod (ν.prod ν)) := by
    convert
      (MeasurePreserving.id μ).prod
        (Measure.measurePreserving_swap (μ := ν) (ν := ν)) using 1
    funext z
    rfl
  have hy : ∀ᵐ z ∂μ.prod (ν.prod ν),
      u (z.1, z.2.2) = v (z.1, z.2.2) := by
    simpa [Prod.swap] using hswap.quasiMeasurePreserving.ae hx
  have hm : (volume : Measure (ℝ × Space d × Space d)).restrict
      (I ×ˢ Set.univ) = μ.prod (ν.prod ν) := by
    rw [spacetime_pair_volume_eq_prod, ← Measure.prod_restrict I Set.univ,
      Measure.restrict_univ]
  rw [hm]
  exact hx.and hy

/-- The entire data class of a public weak solution is invariant under changing
the solution on a space-time null set and the forcing on a domain null set. -/
theorem IsWeakSolution.congr_ae_data (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (D : Set (Space d))
    (u u' f f' : SpaceTime d → ℝ)
    (h : IsWeakSolution s K I D u f)
    (hu : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] u')
    (hf : f =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)] f') :
    IsOpen I ∧ IsOpen D ∧ Bornology.IsBounded D ∧
    AEStronglyMeasurable u' (volume.restrict (I ×ˢ Set.univ)) ∧
    AEStronglyMeasurable f' (volume.restrict (I ×ˢ D)) ∧
    mixedLpNorm ∞ 2 I D u' < ∞ ∧ mixedLpNorm 2 2 I D u' < ∞ ∧
    (∃ U : Set (Space d), IsOpen U ∧ closure D ⊆ U ∧
      (∫⁻ t in I, fractionalEnergy s D U (fun x ↦ u' (t, x))) < ∞) ∧
    (∫⁻ t in I, weightedTailNorm s (fun x ↦ u' (t, x))) < ∞ := by
  rcases h with ⟨hI, hD, hDb, hmeasU, hmeasF, hinfty, h2,
    ⟨U, hU, hDU, henergy⟩, htail, _⟩
  have huD : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)] u' :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono_right (fun _ _ => Set.mem_univ _)) hu
  have hslices := ae_slices_of_ae_spacetime_restrict (I := I) (D := Set.univ) hu
  have henergy' :
      (∫⁻ t in I, fractionalEnergy s D U (fun x ↦ u' (t, x))) < ∞ := by
    have heq : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        fractionalEnergy s D U (fun x ↦ u (t, x)) =
          fractionalEnergy s D U (fun x ↦ u' (t, x)) := by
      filter_upwards [hslices] with t ht
      apply fractionalEnergy_congr_ae s D U
      change ∀ᵐ x ∂(volume : Measure (Space d)), u (t, x) = u' (t, x)
      simpa only [Measure.restrict_univ] using ht
    rwa [lintegral_congr_ae heq] at henergy
  have htail' :
      (∫⁻ t in I, weightedTailNorm s (fun x ↦ u' (t, x))) < ∞ := by
    have heq : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun x ↦ u (t, x)) =
          weightedTailNorm s (fun x ↦ u' (t, x)) := by
      filter_upwards [hslices] with t ht
      apply weightedTailNorm_congr_ae s
      change ∀ᵐ x ∂(volume : Measure (Space d)), u (t, x) = u' (t, x)
      simpa only [Measure.restrict_univ] using ht
    rwa [lintegral_congr_ae heq] at htail
  refine ⟨hI, hD, hDb, hmeasU.congr hu, hmeasF.congr hf, ?_, ?_,
    ⟨U, hU, hDU, henergy'⟩, htail'⟩
  · rwa [mixedLpNorm_congr_ae ∞ 2 I D huD] at hinfty
  · rwa [mixedLpNorm_congr_ae 2 2 I D huD] at h2

/-- Public weak solutions depend only on the solution on all of `I × E` and
the forcing on `I × D`; the three integrability clauses are transported too. -/
theorem IsWeakSolution.congr_ae (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (D : Set (Space d))
    (u u' f f' : SpaceTime d → ℝ)
    (h : IsWeakSolution s K I D u f)
    (hu : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] u')
    (hf : f =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)] f') :
    IsWeakSolution s K I D u' f' := by
  rcases IsWeakSolution.congr_ae_data s K I D u u' f f' h hu hf with
    ⟨hI, hD, hDb, hmeasU, hmeasF, hinfty, h2, henergy, htail⟩
  refine ⟨hI, hD, hDb, hmeasU, hmeasF, hinfty, h2, henergy, htail, ?_⟩
  intro φ φt hφ
  rcases h.2.2.2.2.2.2.2.2.2 φ φt hφ with ⟨hpairU, hpairF, htriple, heq⟩
  have huD : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)] u' :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono_right (fun _ _ => Set.mem_univ _)) hu
  have hpairUA : (fun z => u z * φt z) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)]
      (fun z => u' z * φt z) := by
    filter_upwards [huD] with z hz
    rw [hz]
  have hpairFA : (fun z => f z * φ z) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)]
      (fun z => f' z * φ z) := by
    filter_upwards [hf] with z hz
    rw [hz]
  have htripleA :
      (fun z : ℝ × Space d × Space d ↦
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
            (K z.1 z.2.1 z.2.2).toReal) =ᵐ[
        (volume : Measure (ℝ × Space d × Space d)).restrict (I ×ˢ Set.univ)]
      (fun z ↦
        (u' (z.1, z.2.1) - u' (z.1, z.2.2)) *
          (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
            (K z.1 z.2.1 z.2.2).toReal) := by
    filter_upwards [ae_spacetime_pair_of_ae_spacetime_restrict I hu] with z hz
    rw [hz.1, hz.2]
  have hIntU :
      (∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) =
        ∫ t in I, ∫ x in D, u' (t, x) * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [ae_slices_of_ae_spacetime_restrict huD] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  have hIntF :
      (∫ t in I, ∫ x in D, f (t, x) * φ (t, x)) =
        ∫ t in I, ∫ x in D, f' (t, x) * φ (t, x) := by
    apply integral_congr_ae
    filter_upwards [ae_slices_of_ae_spacetime_restrict hf] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  have hIntE :
      (∫ t in I, energyForm K t (fun x => u (t, x))
        (fun x => φ (t, x))) =
        ∫ t in I, energyForm K t (fun x => u' (t, x))
          (fun x => φ (t, x)) := by
    apply integral_congr_ae
    filter_upwards [ae_slices_of_ae_spacetime_restrict hu] with t ht
    apply energyForm_congr_ae K t
    · change ∀ᵐ x ∂(volume : Measure (Space d)), u (t, x) = u' (t, x)
      simpa only [Measure.restrict_univ] using ht
    · rfl
  refine ⟨hpairU.congr hpairUA, hpairF.congr hpairFA,
    htriple.congr htripleA, ?_⟩
  rw [← hIntU, ← hIntE, ← hIntF]
  exact heq

/-- Spatial localization of the public weak equation, retaining the inherited
local-energy ambient set and the full triple-integrand clause. -/
theorem IsWeakSolution.restrict_space (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (D E : Set (Space d))
    (u f : SpaceTime d → ℝ) (h : IsWeakSolution s K I D u f)
    (hE : IsOpen E) (hED : E ⊆ D) :
    IsWeakSolution s K I E u f := by
  rcases h with ⟨hI, hD, hDb, hmeasU, hmeasF, hinfty, h2,
    ⟨U, hU, hDU, henergy⟩, htail, heq⟩
  have hspace : I ×ˢ E ⊆ I ×ˢ D := Set.prod_mono (Subset.rfl) hED
  have hspaceU : I ×ˢ E ⊆ I ×ˢ Set.univ :=
    Set.prod_mono (Subset.rfl) (Set.subset_univ _)
  have hmeasF' : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) :=
    hmeasF.mono_measure (Measure.restrict_mono_set _ hspace)
  let v := hmeasU.mk u
  have hv : Measurable v := hmeasU.measurable_mk
  have huv : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ)] v := hmeasU.ae_eq_mk
  have huvD : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ D)] v := ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono_right (fun _ _ => Set.mem_univ _)) huv
  have huvE : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ E)] v := ae_restrict_of_ae_restrict_of_subset hspaceU huv
  have hnorm (q : ℝ≥0∞) (hq : mixedLpNorm q 2 I D u < ∞) :
      mixedLpNorm q 2 I E u < ∞ := by
    rw [mixedLpNorm_congr_ae q 2 I E huvE]
    apply lt_of_le_of_lt (mixedLpNorm_mono_space_two q I hED v hv)
    rwa [← mixedLpNorm_congr_ae q 2 I D huvD]
  have henergy' :
      (∫⁻ t in I, fractionalEnergy s E U (fun x ↦ u (t, x))) < ∞ := by
    apply lt_of_le_of_lt _ henergy
    apply lintegral_mono
    intro t
    exact fractionalEnergy_mono s _ hED (Subset.rfl)
  have hboundE : Bornology.IsBounded E := hDb.subset hED
  have hclosureE : closure E ⊆ U := (closure_mono hED).trans hDU
  refine ⟨hI, hE, hboundE, hmeasU, hmeasF',
    hnorm ∞ hinfty, hnorm 2 h2, ⟨U, hU, hclosureE, henergy'⟩,
    htail, ?_⟩
  intro φ φt hφ
  have hzeroD : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Dᶜ)] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl) (Set.compl_subset_compl.mpr hED)) hφ.2.1
  have hφD : IsWeakTestFunction s I D φ φt :=
    ⟨hφ.1, hzeroD, hφ.2.2⟩
  rcases heq φ φt hφD with ⟨hpairU, hpairF, htriple, hident⟩
  have hφtzero := HasWeakTimeDerivative.zero_outside I hI E φ φt
    hφ.1 hφ.2.1
  have hpairU' : Integrable (fun z => u z * φt z)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) :=
    hpairU.mono_measure (Measure.restrict_mono_set _ hspace)
  have hpairF' : Integrable (fun z => f z * φ z)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) :=
    hpairF.mono_measure (Measure.restrict_mono_set _ hspace)
  have hIntU :
      (∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) =
        ∫ t in I, ∫ x in E, u (t, x) * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [ae_slices_of_ae_spacetime_restrict hφtzero] with t ht
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      hD.measurableSet.nullMeasurableSet hED
    filter_upwards [ae_imp_of_ae_restrict ht] with x hx hmem
    simpa only [Pi.zero_apply, mul_zero] using congrArg (fun a => u (t, x) * a) (hx hmem.2)
  have hIntF :
      (∫ t in I, ∫ x in D, f (t, x) * φ (t, x)) =
        ∫ t in I, ∫ x in E, f (t, x) * φ (t, x) := by
    apply integral_congr_ae
    filter_upwards [ae_slices_of_ae_spacetime_restrict hφ.2.1] with t ht
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      hD.measurableSet.nullMeasurableSet hED
    filter_upwards [ae_imp_of_ae_restrict ht] with x hx hmem
    simpa only [Pi.zero_apply, mul_zero] using congrArg (fun a => f (t, x) * a) (hx hmem.2)
  refine ⟨hpairU', hpairF', htriple, ?_⟩
  rw [← hIntU, ← hIntF]
  exact hident

/-- Every data clause of a public weak solution passes to a smaller time
interval and spatial domain. The equation requires extension of supported
tests and is handled separately. -/
theorem IsWeakSolution.restrict_data (s : ℝ) (K : Kernel d)
    (I J : Set ℝ) (D E : Set (Space d))
    (u f : SpaceTime d → ℝ) (h : IsWeakSolution s K I D u f)
    (hJ : IsOpen J) (hJI : J ⊆ I)
    (hE : IsOpen E) (hED : E ⊆ D) :
    IsOpen J ∧ IsOpen E ∧ Bornology.IsBounded E ∧
    AEStronglyMeasurable u (volume.restrict (J ×ˢ Set.univ)) ∧
    AEStronglyMeasurable f (volume.restrict (J ×ˢ E)) ∧
    mixedLpNorm ∞ 2 J E u < ∞ ∧ mixedLpNorm 2 2 J E u < ∞ ∧
    (∃ U : Set (Space d), IsOpen U ∧ closure E ⊆ U ∧
      (∫⁻ t in J, fractionalEnergy s E U (fun x ↦ u (t, x))) < ∞) ∧
    (∫⁻ t in J, weightedTailNorm s (fun x ↦ u (t, x))) < ∞ := by
  rcases IsWeakSolution.restrict_space s K I D E u f h hE hED with
    ⟨_, _, hEb, hmeasU, hmeasF, hinfty, htwo,
      ⟨U, hU, hEU, henergy⟩, htail, _⟩
  have hspace : J ×ˢ (Set.univ : Set (Space d)) ⊆
      I ×ˢ (Set.univ : Set (Space d)) :=
    Set.prod_mono hJI (Subset.rfl)
  have hdomain : J ×ˢ E ⊆ I ×ˢ E :=
    Set.prod_mono hJI (Subset.rfl)
  refine ⟨hJ, hE, hEb,
    hmeasU.mono_measure (Measure.restrict_mono_set _ hspace),
    hmeasF.mono_measure (Measure.restrict_mono_set _ hdomain),
    (mixedLpNorm_mono_time ∞ 2 hJI E u).trans_lt hinfty,
    (mixedLpNorm_mono_time 2 2 hJI E u).trans_lt htwo,
    ⟨U, hU, hEU, ?_⟩, ?_⟩
  · exact (lintegral_mono_set hJI).trans_lt henergy
  · exact (lintegral_mono_set hJI).trans_lt htail

/-- Both public mixed-norm bounds survive normalization, even when the given
solution is only almost everywhere measurable. -/
theorem IsWeakSolution.rescale_mixed_data (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (D : Set (Space d)) (u f : SpaceTime d → ℝ)
    (h : IsWeakSolution s K I D u f)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    mixedLpNorm ∞ 2 (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z)) < ∞ ∧
    mixedLpNorm 2 2 (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z)) < ∞ := by
  rcases h with ⟨hI, hD, _, hmeas, _, hinfty, htwo, _, _, _⟩
  let v := hmeas.mk u
  have hv : Measurable v := hmeas.measurable_mk
  have huv : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ)] v := hmeas.ae_eq_mk
  have huvD : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ D)] v := ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono_right (fun _ _ => Set.mem_univ _)) huv
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  have hpre : P ⁻¹' (I ×ˢ D) = (T ⁻¹' I) ×ˢ (S ⁻¹' D) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod]
    rfl
  have hscaled : (fun z => a⁻¹ * u (P z)) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict
        ((T ⁻¹' I) ×ˢ (S ⁻¹' D))]
      (fun z => a⁻¹ * v (P z)) := by
    rw [← hpre]
    filter_upwards [spacetimeAffine_ae_pull t₀ x₀ R s hR O
      (I ×ˢ D) huvD] with z hz
    rw [hz]
  have hnorm (q : ℝ≥0∞) (hq : mixedLpNorm q 2 I D u < ∞) :
      mixedLpNorm q 2 (T ⁻¹' I) (S ⁻¹' D)
        (fun z => a⁻¹ * u (P z)) < ∞ := by
    rw [mixedLpNorm_congr_ae q 2 (T ⁻¹' I) (S ⁻¹' D) hscaled]
    have heq := mixedLpNorm_rescaled_data q 2 I D hI.measurableSet
      hD.measurableSet v hv t₀ x₀ R s a hR ha O
    change mixedLpNorm q 2 (T ⁻¹' I) (S ⁻¹' D)
      (fun z => a⁻¹ * v (P z)) = _ at heq
    rw [heq]
    have hqv : mixedLpNorm q 2 I D v < ∞ := by
      rwa [← mixedLpNorm_congr_ae q 2 I D huvD]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by finiteness) (by finiteness))) hqv
  exact ⟨hnorm ∞ hinfty, hnorm 2 htwo⟩

/-- A scalar multiple of an a.e. measurable field remains a.e. measurable
after parabolic affine pullback of both the field and its domain. -/
theorem aestronglyMeasurable_affine_mul (s c : ℝ)
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict A))
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    AEStronglyMeasurable
      (fun z => c * u (spacetimeAffine t₀ x₀ R s hR O z))
      ((volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) := by
  let v := hu.mk u
  have hv : Measurable v := hu.measurable_mk
  have hvm : Measurable (fun z =>
      c * v (spacetimeAffine t₀ x₀ R s hR O z)) :=
    measurable_const.mul (hv.comp
      (spacetimeAffine t₀ x₀ R s hR O).continuous.measurable)
  have heq : (fun z => c * v (spacetimeAffine t₀ x₀ R s hR O z)) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)]
      (fun z => c * u (spacetimeAffine t₀ x₀ R s hR O z)) := by
    filter_upwards [spacetimeAffine_ae_pull t₀ x₀ R s hR O A
      hu.ae_eq_mk] with z hz
    rw [hz]
  exact hvm.aestronglyMeasurable.congr heq

/-- The normalized public solution and its correctly scaled forcing retain
their respective a.e. measurability domains. -/
theorem IsWeakSolution.rescale_measurable_data (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (D : Set (Space d)) (u f : SpaceTime d → ℝ)
    (h : IsWeakSolution s K I D u f)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ)
    (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    AEStronglyMeasurable
      (fun z => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z))
      (volume.restrict ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ Set.univ)) ∧
    AEStronglyMeasurable
      (fun z => (R ^ (2 * s) / a) *
        f (spacetimeAffine t₀ x₀ R s hR O z))
      (volume.restrict ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ
        (spatialAffine x₀ R hR O ⁻¹' D))) := by
  have hpre (B : Set (Space d)) :
      spacetimeAffine t₀ x₀ R s hR O ⁻¹' (I ×ˢ B) =
        (timeAffine t₀ R s hR ⁻¹' I) ×ˢ
          (spatialAffine x₀ R hR O ⁻¹' B) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod]
    rfl
  refine ⟨?_, ?_⟩
  · simpa only [hpre, Set.preimage_univ] using
      (aestronglyMeasurable_affine_mul s a⁻¹ (I ×ˢ Set.univ) u
        h.2.2.2.1 t₀ x₀ R hR O)
  · simpa only [hpre] using
      (aestronglyMeasurable_affine_mul s (R ^ (2 * s) / a)
        (I ×ˢ D) f h.2.2.2.2.1 t₀ x₀ R hR O)

/-- The local-energy witness of a public weak solution is transported to the
normalized domain without requiring global fractional Sobolev membership. -/
theorem IsWeakSolution.rescale_local_energy_data (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (D : Set (Space d)) (u f : SpaceTime d → ℝ)
    (h : IsWeakSolution s K I D u f)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ)
    (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ∃ V : Set (Space d), IsOpen V ∧
      closure (spatialAffine x₀ R hR O ⁻¹' D) ⊆ V ∧
      (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
        fractionalEnergy s (spatialAffine x₀ R hR O ⁻¹' D) V
          (fun x => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O (t, x)))) < ∞ := by
  rcases h with ⟨hI, hD, _, hmeas, _, _, _,
    ⟨U, hU, hDU, henergy⟩, _, _⟩
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let v := hmeas.mk u
  have hv : Measurable v := hmeas.measurable_mk
  have huv : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ)] v := hmeas.ae_eq_mk
  have hsection := ae_slices_of_ae_spacetime_restrict huv
  have henergyV :
      (∫⁻ t in I, fractionalEnergy s D U (fun x => v (t, x))) < ∞ := by
    have heq : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        fractionalEnergy s D U (fun x => u (t, x)) =
          fractionalEnergy s D U (fun x => v (t, x)) := by
      filter_upwards [hsection] with t ht
      apply fractionalEnergy_congr_ae s D U
      change ∀ᵐ x ∂(volume : Measure (Space d)), u (t, x) = v (t, x)
      simpa only [Measure.restrict_univ] using ht
    rwa [lintegral_congr_ae heq] at henergy
  have hpre : P ⁻¹' (I ×ˢ (Set.univ : Set (Space d))) =
      (T ⁻¹' I) ×ˢ Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  have hscaled : (fun z => a⁻¹ * u (P z)) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict
        ((T ⁻¹' I) ×ˢ Set.univ)] (fun z => a⁻¹ * v (P z)) := by
    rw [← hpre]
    filter_upwards [spacetimeAffine_ae_pull t₀ x₀ R s hR O
      (I ×ˢ Set.univ) huv] with z hz
    rw [hz]
  have hscaledEnergy : ∀ᵐ t ∂(volume : Measure ℝ).restrict (T ⁻¹' I),
      fractionalEnergy s (S ⁻¹' D) (S ⁻¹' U)
        (fun x => a⁻¹ * u (P (t, x))) =
      fractionalEnergy s (S ⁻¹' D) (S ⁻¹' U)
        (fun x => a⁻¹ * v (P (t, x))) := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hscaled] with t ht
    apply fractionalEnergy_congr_ae s (S ⁻¹' D) (S ⁻¹' U)
    change ∀ᵐ x ∂(volume : Measure (Space d)),
      a⁻¹ * u (P (t, x)) = a⁻¹ * v (P (t, x))
    simpa only [Measure.restrict_univ] using ht
  have hV : IsOpen (S ⁻¹' U) := hU.preimage S.continuous
  have hDV : closure (S ⁻¹' D) ⊆ S ⁻¹' U := by
    rw [← S.preimage_closure]
    exact Set.preimage_mono hDU
  refine ⟨S ⁻¹' U, hV, hDV, ?_⟩
  rw [lintegral_congr_ae hscaledEnergy]
  have hscale := fractionalEnergy_time_spatialAffine_amplitude s a⁻¹
    I hI.measurableSet D U hD.measurableSet hU.measurableSet
    v hv t₀ x₀ R hR O
  change (∫⁻ t in T ⁻¹' I,
      fractionalEnergy s (S ⁻¹' D) (S ⁻¹' U)
        (fun x => a⁻¹ * v (P (t, x)))) = _ at hscale
  rw [hscale]
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    henergyV

/-- The full time-integrated weighted-tail clause survives normalization. -/
theorem IsWeakSolution.rescale_tail_data (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (K : Kernel d) (I : Set ℝ) (D : Set (Space d))
    (u f : SpaceTime d → ℝ) (h : IsWeakSolution s K I D u f)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
      weightedTailNorm s
        (fun x => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O (t, x)))) < ∞ := by
  rcases h with ⟨hI, _, _, hmeas, _, _, _, _, htail, _⟩
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let v := hmeas.mk u
  have hv : Measurable v := hmeas.measurable_mk
  have huv : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ)] v := hmeas.ae_eq_mk
  have htailV :
      (∫⁻ t in I, weightedTailNorm s (fun x => v (t, x))) < ∞ := by
    have heq : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun x => u (t, x)) =
          weightedTailNorm s (fun x => v (t, x)) := by
      filter_upwards [ae_slices_of_ae_spacetime_restrict huv] with t ht
      apply weightedTailNorm_congr_ae s
      change ∀ᵐ x ∂(volume : Measure (Space d)), u (t, x) = v (t, x)
      simpa only [Measure.restrict_univ] using ht
    rwa [lintegral_congr_ae heq] at htail
  have hpre : P ⁻¹' (I ×ˢ (Set.univ : Set (Space d))) =
      (T ⁻¹' I) ×ˢ Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  have hscaled : (fun z => a⁻¹ * u (P z)) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict
        ((T ⁻¹' I) ×ˢ Set.univ)] (fun z => a⁻¹ * v (P z)) := by
    rw [← hpre]
    filter_upwards [spacetimeAffine_ae_pull t₀ x₀ R s hR O
      (I ×ˢ Set.univ) huv] with z hz
    rw [hz]
  have htailEq : ∀ᵐ t ∂(volume : Measure ℝ).restrict (T ⁻¹' I),
      weightedTailNorm s (fun x => a⁻¹ * u (P (t, x))) =
        weightedTailNorm s (fun x => a⁻¹ * v (P (t, x))) := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hscaled] with t ht
    apply weightedTailNorm_congr_ae s
    change ∀ᵐ x ∂(volume : Measure (Space d)),
      a⁻¹ * u (P (t, x)) = a⁻¹ * v (P (t, x))
    simpa only [Measure.restrict_univ] using ht
  rw [lintegral_congr_ae htailEq]
  let C : ℝ≥0∞ := ENNReal.ofReal |a⁻¹| *
    (ENNReal.ofReal ((R ^ d)⁻¹) *
      ENNReal.ofReal ((1 + ‖x₀‖ + R) ^ ((d : ℝ) + 2 * s)))
  have hpoint (t : ℝ) :
      weightedTailNorm s (fun x => a⁻¹ * v (P (t, x))) ≤
        C * weightedTailNorm s (fun x => v (T t, x)) := by
    have hvt : Measurable (fun x => v (T t, x)) :=
      hv.comp (measurable_const.prodMk measurable_id)
    calc
      weightedTailNorm s (fun x => a⁻¹ * v (P (t, x))) =
          ENNReal.ofReal |a⁻¹| *
            weightedTailNorm s (fun x => v (T t, S x)) := by
        exact weightedTailNorm_smul s a⁻¹ _
      _ ≤ ENNReal.ofReal |a⁻¹| *
          (ENNReal.ofReal ((R ^ d)⁻¹) *
            ENNReal.ofReal ((1 + ‖x₀‖ + R) ^ ((d : ℝ) + 2 * s)) *
              weightedTailNorm s (fun x => v (T t, x))) :=
        mul_le_mul_of_nonneg_left (weightedTailNorm_spatialAffine_le
          hd s hs _ hvt x₀ R hR O) bot_le
      _ = C * weightedTailNorm s (fun x => v (T t, x)) := by
        simp only [C]
        ac_rfl
  apply lt_of_le_of_lt (lintegral_mono hpoint)
  rw [lintegral_const_mul' _ _ (by finiteness)]
  rw [timeAffine_lintegral_restrict t₀ R s hR I hI.measurableSet _
    (measurable_weightedTailNorm_time s hv)]
  exact ENNReal.mul_lt_top (by finiteness)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htailV)

/-- The affine map used for the space-time energy integrand. -/
def spacetimePairAffine (t₀ : ℝ) (x₀ : Space d) (R s : ℝ)
    (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (ℝ × Space d × Space d) ≃ₜ (ℝ × Space d × Space d) :=
  Homeomorph.prodCongr (timeAffine t₀ R s hR)
    (spatialPairAffine x₀ R hR O)

/-- The triple-integrand measure has the time and two spatial Jacobians. -/
theorem spacetimePairAffine_map_volume (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Measure.map (spacetimePairAffine t₀ x₀ R s hR O)
      (volume : Measure (ℝ × Space d × Space d)) =
      (ENNReal.ofReal ((R ^ (2 * s))⁻¹) *
        ENNReal.ofReal ((R ^ (2 * d))⁻¹)) •
        (volume : Measure (ℝ × Space d × Space d)) := by
  rw [spacetime_pair_volume_eq_prod]
  change Measure.map
    (Prod.map (timeAffine t₀ R s hR) (spatialPairAffine x₀ R hR O))
      ((volume : Measure ℝ).prod (volume : Measure (Space d × Space d))) = _
  rw [← Measure.map_prod_map (volume : Measure ℝ)
    (volume : Measure (Space d × Space d))
    (timeAffine t₀ R s hR).continuous.measurable
    (spatialPairAffine x₀ R hR O).continuous.measurable,
    timeAffine_map_volume, spatialPairAffine_map_volume,
    Measure.prod_smul_right, Measure.prod_smul_left, smul_smul]
  rw [← space_pair_volume_eq_prod]
  congr 1
  ac_rfl

/-- Restricting the triple-integrand measure commutes with affine pullback. -/
theorem spacetimePairAffine_map_restrict (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (ℝ × Space d × Space d)) (hA : MeasurableSet A) :
    Measure.map (spacetimePairAffine t₀ x₀ R s hR O)
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        (spacetimePairAffine t₀ x₀ R s hR O ⁻¹' A)) =
      (ENNReal.ofReal ((R ^ (2 * s))⁻¹) *
        ENNReal.ofReal ((R ^ (2 * d))⁻¹)) •
        (volume : Measure (ℝ × Space d × Space d)).restrict A := by
  rw [← Measure.restrict_map
    (spacetimePairAffine t₀ x₀ R s hR O).continuous.measurable hA,
    spacetimePairAffine_map_volume, Measure.restrict_smul]

/-- Transport of the exact triple-integrand certificate in the public weak
equation. This uses only the given integrability, not a global Hˢ assumption. -/
theorem energyIntegrand_time_rescale_integrable (K : Kernel d)
    (s cᵥ c𝓌 : ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (v w : ℝ → Space d → ℝ)
    (hF : Integrable
      (fun z : ℝ × Space d × Space d =>
        energyIntegrand K z.1 (v z.1) (w z.1) z.2)
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        (I ×ˢ Set.univ)))
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Integrable
      (fun z : ℝ × Space d × Space d =>
        energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) z.1
          (fun x => cᵥ * v (timeAffine t₀ R s hR z.1)
            (spatialAffine x₀ R hR O x))
          (fun x => c𝓌 * w (timeAffine t₀ R s hR z.1)
            (spatialAffine x₀ R hR O x)) z.2)
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ Set.univ)) := by
  let P := spacetimePairAffine t₀ x₀ R s hR O
  let F : ℝ × Space d × Space d → ℝ := fun z =>
    energyIntegrand K z.1 (v z.1) (w z.1) z.2
  have hmap : Integrable F
      (Measure.map P ((volume : Measure (ℝ × Space d × Space d)).restrict
        (P ⁻¹' (I ×ˢ Set.univ)))) := by
    rw [spacetimePairAffine_map_restrict t₀ x₀ R s hR O
      (I ×ˢ Set.univ) (hI.prod MeasurableSet.univ)]
    exact hF.smul_measure (by finiteness)
  have hcomp : Integrable (fun z => F (P z))
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        (P ⁻¹' (I ×ˢ Set.univ))) :=
    (integrable_map_measure hmap.aestronglyMeasurable
      P.continuous.measurable.aemeasurable).1 hmap
  have hpre : P ⁻¹' (I ×ˢ (Set.univ : Set (Space d × Space d))) =
      (timeAffine t₀ R s hR ⁻¹' I) ×ˢ Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  rw [hpre] at hcomp
  have hscaled := hcomp.const_mul (cᵥ * c𝓌 * R ^ ((d : ℝ) + 2 * s))
  convert hscaled using 1
  funext z
  exact energyIntegrand_spatialAffine K s cᵥ c𝓌
    (v (timeAffine t₀ R s hR z.1))
    (w (timeAffine t₀ R s hR z.1)) t₀ x₀ R hR O z.1 z.2

/-- A.e. spatial integrability supplied by the public triple clause suffices
for the integrated form identity; no pointwise-in-time Hˢ assumption is used. -/
theorem energyForm_time_rescale_of_triple_integrable (K : Kernel d)
    (s cᵥ c𝓌 : ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (v w : ℝ → Space d → ℝ)
    (hF : Integrable
      (fun z : ℝ × Space d × Space d =>
        energyIntegrand K z.1 (v z.1) (w z.1) z.2)
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        (I ×ˢ Set.univ)))
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (∫ t in timeAffine t₀ R s hR ⁻¹' I,
      energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => cᵥ * v (timeAffine t₀ R s hR t)
          (spatialAffine x₀ R hR O x))
        (fun x => c𝓌 * w (timeAffine t₀ R s hR t)
          (spatialAffine x₀ R hR O x))) =
      cᵥ * c𝓌 * R ^ (-(d : ℝ)) *
        (∫ t in I, energyForm K t (v t) (w t)) := by
  have hFprod : Integrable
      (fun z : ℝ × Space d × Space d =>
        energyIntegrand K z.1 (v z.1) (w z.1) z.2)
      (((volume : Measure ℝ).restrict I).prod
        (volume : Measure (Space d × Space d))) := by
    rw [spacetime_pair_volume_eq_prod,
      ← Measure.prod_restrict I Set.univ, Measure.restrict_univ,
      ← space_pair_volume_eq_prod] at hF
    exact hF
  have hspace : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      Integrable (energyIntegrand K t (v t) (w t))
        (volume : Measure (Space d × Space d)) := hFprod.prod_right_ae
  have hpoint : ∀ᵐ t ∂(volume : Measure ℝ).restrict
      (timeAffine t₀ R s hR ⁻¹' I),
      energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => cᵥ * v (timeAffine t₀ R s hR t)
          (spatialAffine x₀ R hR O x))
        (fun x => c𝓌 * w (timeAffine t₀ R s hR t)
          (spatialAffine x₀ R hR O x)) =
      cᵥ * c𝓌 * R ^ (2 * s - d) *
        energyForm K (timeAffine t₀ R s hR t)
          (v (timeAffine t₀ R s hR t))
          (w (timeAffine t₀ R s hR t)) := by
    filter_upwards [timeAffine_ae_pull t₀ R s hR I hspace] with t ht
    exact energyForm_rescale_of_integrable K s cᵥ c𝓌
      (v (timeAffine t₀ R s hR t)) (w (timeAffine t₀ R s hR t))
      t₀ x₀ R hR O t ht
  rw [integral_congr_ae hpoint, integral_const_mul]
  have htime := timeAffine_integral_restrict_any t₀ R s hR I hI
    (fun t => energyForm K t (v t) (w t))
  rw [htime]
  have he : R ^ (2 * s - d) * (R ^ (2 * s))⁻¹ =
      R ^ (-(d : ℝ)) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub hR]
    congr 1
    ring
  calc
    _ = cᵥ * c𝓌 * (R ^ (2 * s - d) * (R ^ (2 * s))⁻¹) *
        (∫ t in I, energyForm K t (v t) (w t)) := by ring
    _ = _ := by rw [he]

/-- Affine substitution for an integrable public pairing on a restricted
space-time domain, including the integrability certificate. -/
theorem spacetimeAffine_integral_restrict_of_integrable
    (t₀ : ℝ) (x₀ : Space d) (R s c : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (SpaceTime d)) (hA : MeasurableSet A)
    (F : SpaceTime d → ℝ)
    (hF : Integrable F ((volume : Measure (SpaceTime d)).restrict A)) :
    Integrable (fun z => c * F (spacetimeAffine t₀ x₀ R s hR O z))
      ((volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) ∧
    (∫ z, c * F (spacetimeAffine t₀ x₀ R s hR O z)
      ∂(volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) =
      c * (R ^ (d + 2 * s))⁻¹ *
        ∫ z, F z ∂(volume : Measure (SpaceTime d)).restrict A := by
  let P := spacetimeAffine t₀ x₀ R s hR O
  have hmap : Integrable F
      (Measure.map P ((volume : Measure (SpaceTime d)).restrict
        (P ⁻¹' A))) := by
    rw [spacetimeAffine_map_restrict t₀ x₀ R s hR O A hA]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun z => F (P z))
      ((volume : Measure (SpaceTime d)).restrict (P ⁻¹' A)) :=
    (integrable_map_measure hmap.aestronglyMeasurable
      P.continuous.measurable.aemeasurable).1 hmap
  refine ⟨hcomp.const_mul c, ?_⟩
  rw [integral_const_mul, ← integral_map P.continuous.measurable.aemeasurable
    hmap.aestronglyMeasurable,
    spacetimeAffine_map_restrict t₀ x₀ R s hR O A hA,
    integral_smul_measure]
  simp only [ENNReal.toReal_ofReal,
    inv_nonneg.mpr (Real.rpow_pos_of_pos hR _).le]
  ring

/-- Open, bounded public domains remain open and bounded after normalization. -/
theorem IsWeakSolution.rescale_domain_data (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (D : Set (Space d)) (u f : SpaceTime d → ℝ)
    (h : IsWeakSolution s K I D u f)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsOpen (timeAffine t₀ R s hR ⁻¹' I) ∧
    IsOpen (spatialAffine x₀ R hR O ⁻¹' D) ∧
    Bornology.IsBounded (spatialAffine x₀ R hR O ⁻¹' D) := by
  let S := spatialAffine x₀ R hR O
  refine ⟨h.1.preimage (timeAffine t₀ R s hR).continuous,
    h.2.1.preimage S.continuous, ?_⟩
  have hcompact : IsCompact (S.symm '' closure D) :=
    h.2.2.1.isCompact_closure.image S.symm.continuous
  apply hcompact.isBounded.subset
  intro x hx
  exact ⟨S x, subset_closure hx, by simp⟩

/-- Fubini for a public space-time pairing on a product restriction. -/
theorem integral_spacetime_restrict_eq_iterated_of_integrable
    (I : Set ℝ) (D : Set (Space d)) (F : SpaceTime d → ℝ)
    (hF : Integrable F
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    (∫ z, F z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) =
      ∫ t in I, ∫ x in D, F (t, x) := by
  rw [spacetime_restrict_eq_prod] at hF ⊢
  exact integral_prod F hF

/-- Normalization of the complete public weak-solution predicate. -/
theorem IsWeakSolution.rescale (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (K : Kernel d) (I : Set ℝ) (D : Set (Space d))
    (u f : SpaceTime d → ℝ) (h : IsWeakSolution s K I D u f)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsWeakSolution s (energyFormScaledKernel K s t₀ x₀ R hR O)
      (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z))
      (fun z => (R ^ (2 * s) / a) *
        f (spacetimeAffine t₀ x₀ R s hR O z)) := by
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let Ir := T ⁻¹' I
  let Dr := S ⁻¹' D
  let ur : SpaceTime d → ℝ := fun z => a⁻¹ * u (P z)
  let fr : SpaceTime d → ℝ := fun z => (R ^ (2 * s) / a) * f (P z)
  have hgeom := IsWeakSolution.rescale_domain_data s K I D u f h
    t₀ x₀ R hR O
  have hmeas := IsWeakSolution.rescale_measurable_data s K I D u f h
    t₀ x₀ R a hR O
  have hnorm := IsWeakSolution.rescale_mixed_data s K I D u f h
    t₀ x₀ R a hR ha O
  have henergy := IsWeakSolution.rescale_local_energy_data s K I D u f h
    t₀ x₀ R a hR O
  have htail := IsWeakSolution.rescale_tail_data hd s hs K I D u f h
    t₀ x₀ R a hR O
  change IsWeakSolution s (energyFormScaledKernel K s t₀ x₀ R hR O)
    Ir Dr ur fr
  refine ⟨hgeom.1, hgeom.2.1, hgeom.2.2,
    hmeas.1, hmeas.2, hnorm.1, hnorm.2, henergy, htail, ?_⟩
  intro ψ ψt hψ
  let φ : SpaceTime d → ℝ := fun z => a⁻¹ * ψ (P.symm z)
  let φt : SpaceTime d → ℝ := fun z => (R ^ (2 * s))⁻¹ * a⁻¹ *
    ψt (P.symm z)
  have hφ : IsWeakTestFunction s I D φ φt :=
    IsWeakTestFunction.inverse_rescale s I h.1.measurableSet D ψ ψt
      t₀ x₀ R a⁻¹ hR O hψ
  rcases h.2.2.2.2.2.2.2.2.2 φ φt hφ with
    ⟨hpairU, hpairF, htriple, heq⟩
  have hpre : P ⁻¹' (I ×ˢ D) = Ir ×ˢ Dr := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod]
    rfl
  have hpow : R ^ (2 * s) ≠ 0 :=
    (Real.rpow_pos_of_pos hR _).ne'
  have ha0 : a ≠ 0 := ha.ne'
  have hUfun (z : SpaceTime d) :
      ur z * ψt z = R ^ (2 * s) * (u (P z) * φt (P z)) := by
    simp only [ur, φt, P.symm_apply_apply]
    field_simp [hpow, ha0]
  have hFfun (z : SpaceTime d) :
      fr z * ψ z = R ^ (2 * s) * (f (P z) * φ (P z)) := by
    simp only [fr, φ, P.symm_apply_apply]
    field_simp [ha0]
  have hψfun (z : SpaceTime d) : a * φ (P z) = ψ z := by
    simp [φ, ha0]
  have hcoef : R ^ (2 * s) * (R ^ (d + 2 * s))⁻¹ =
      R ^ (-(d : ℝ)) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub hR]
    congr 1
    ring
  have hUtrans := spacetimeAffine_integral_restrict_of_integrable
    t₀ x₀ R s (R ^ (2 * s)) hR O (I ×ˢ D)
    (h.1.measurableSet.prod h.2.1.measurableSet)
    (fun z => u z * φt z) hpairU
  rw [hpre] at hUtrans
  have hFtrans := spacetimeAffine_integral_restrict_of_integrable
    t₀ x₀ R s (R ^ (2 * s)) hR O (I ×ˢ D)
    (h.1.measurableSet.prod h.2.1.measurableSet)
    (fun z => f z * φ z) hpairF
  rw [hpre] at hFtrans
  have hpairUr : Integrable (fun z => ur z * ψt z)
      (volume.restrict (Ir ×ˢ Dr)) := by
    convert hUtrans.1 using 1
    funext z
    exact hUfun z
  have hpairFr : Integrable (fun z => fr z * ψ z)
      (volume.restrict (Ir ×ˢ Dr)) := by
    convert hFtrans.1 using 1
    funext z
    exact hFfun z
  have htriple' : Integrable
      (fun z : ℝ × Space d × Space d =>
        energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) z.1
          (fun x => ur (z.1, x)) (fun x => ψ (z.1, x)) z.2)
      (volume.restrict (Ir ×ˢ Set.univ)) := by
    have htriple0 : Integrable
        (fun z : ℝ × Space d × Space d =>
          energyIntegrand K z.1 (fun x => u (z.1, x))
            (fun x => φ (z.1, x)) z.2)
        (volume.restrict (I ×ˢ Set.univ)) := htriple
    have ht := energyIntegrand_time_rescale_integrable K s a⁻¹ a I
      h.1.measurableSet (fun t x => u (t, x))
      (fun t x => φ (t, x)) htriple0 t₀ x₀ R hR O
    convert ht using 1
    funext z
    congr 1
    funext x
    exact (hψfun (z.1, x)).symm
  have hform :
      (∫ t in Ir, energyForm (energyFormScaledKernel K s t₀ x₀ R hR O)
        t (fun x => ur (t, x)) (fun x => ψ (t, x))) =
      R ^ (-(d : ℝ)) *
        (∫ t in I, energyForm K t (fun x => u (t, x))
          (fun x => φ (t, x))) := by
    have htriple0 : Integrable
        (fun z : ℝ × Space d × Space d =>
          energyIntegrand K z.1 (fun x => u (z.1, x))
            (fun x => φ (z.1, x)) z.2)
        (volume.restrict (I ×ˢ Set.univ)) := htriple
    have ht := energyForm_time_rescale_of_triple_integrable K s a⁻¹ a
      I h.1.measurableSet (fun t x => u (t, x))
      (fun t x => φ (t, x)) htriple0 t₀ x₀ R hR O
    convert ht using 1
    · apply integral_congr_ae
      filter_upwards [] with t
      congr 1
      funext x
      exact (hψfun (t, x)).symm
    · rw [inv_mul_cancel₀ ha0]
      ring
  have hUint : (∫ t in Ir, ∫ x in Dr, ur (t, x) * ψt (t, x)) =
      R ^ (-(d : ℝ)) *
        (∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) := by
    rw [← integral_spacetime_restrict_eq_iterated_of_integrable
      Ir Dr _ hpairUr]
    have hfun : (fun z => ur z * ψt z) =
        (fun z => R ^ (2 * s) * (u (P z) * φt (P z))) :=
      funext hUfun
    rw [hfun, hUtrans.2, hcoef,
      integral_spacetime_restrict_eq_iterated_of_integrable
        I D _ hpairU]
  have hFint : (∫ t in Ir, ∫ x in Dr, fr (t, x) * ψ (t, x)) =
      R ^ (-(d : ℝ)) *
        (∫ t in I, ∫ x in D, f (t, x) * φ (t, x)) := by
    rw [← integral_spacetime_restrict_eq_iterated_of_integrable
      Ir Dr _ hpairFr]
    have hfun : (fun z => fr z * ψ z) =
        (fun z => R ^ (2 * s) * (f (P z) * φ (P z))) :=
      funext hFfun
    rw [hfun, hFtrans.2, hcoef,
      integral_spacetime_restrict_eq_iterated_of_integrable
        I D _ hpairF]
  refine ⟨hpairUr, hpairFr, htriple', ?_⟩
  rw [hUint, hFint, hform]
  calc
    -(R ^ (-(d : ℝ)) *
        (∫ t in I, ∫ x in D, u (t, x) * φt (t, x))) +
        R ^ (-(d : ℝ)) *
          (∫ t in I, energyForm K t (fun x => u (t, x))
            (fun x => φ (t, x))) =
      R ^ (-(d : ℝ)) *
        (-(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) +
          (∫ t in I, energyForm K t (fun x => u (t, x))
            (fun x => φ (t, x)))) := by ring
    _ = _ := by rw [heq]

open scoped ContDiff in
/-- A public compactly supported test admits a smooth temporal cutoff that is
identically one on an open neighborhood of its temporal support. -/
theorem IsWeakTestFunction.exists_smooth_time_cutoff (s : ℝ)
    (J : Set ℝ) (D : Set (Space d)) (φ φt : SpaceTime d → ℝ)
    (hJ : IsOpen J) (hφ : IsWeakTestFunction s J D φ φt) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      Set.range χ ⊆ Set.Icc 0 1 ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ J ∧
      ∃ V : Set ℝ, IsOpen V ∧
        (∀ z : SpaceTime d, φ z ≠ 0 → z.1 ∈ V) ∧
        (∀ t ∈ V, χ t = 1) := by
  let A : Set ℝ := Prod.fst '' tsupport φ
  have hAcompact : IsCompact A :=
    hφ.2.2.1.image continuous_fst
  have hAJ : A ⊆ J := by
    rintro t ⟨z, hz, rfl⟩
    exact (hφ.2.2.2.1 hz).1
  obtain ⟨V, hV, hAV, hclosureV, hcompactV⟩ :=
    exists_open_between_and_isCompact_closure hAcompact hJ hAJ
  obtain ⟨W, hW, hclosureVW, hclosureW, hcompactW⟩ :=
    exists_open_between_and_isCompact_closure hcompactV hJ hclosureV
  obtain ⟨χ, hχdiff, hχrange, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW
      isClosed_closure hclosureVW
  refine ⟨χ, hχdiff, hχrange, ?_, ?_, V, hV, ?_, ?_⟩
  · change IsCompact (tsupport χ)
    rwa [tsupport, hχsupport]
  · rwa [tsupport, hχsupport]
  · intro z hz
    apply hAV
    exact ⟨z, subset_tsupport φ (show z ∈ Function.support φ from hz), rfl⟩
  · intro t ht
    exact (hχone t).mp (subset_closure ht)

/-- Multiplying a time test by a cutoff equal to one near the support of a
space-time field does not alter its weak-derivative pairing with that field. -/
theorem time_cutoff_deriv_mul_on_support
    (φ : SpaceTime d → ℝ) (χ η : ℝ → ℝ)
    (V : Set ℝ) (hV : IsOpen V)
    (hφV : ∀ z : SpaceTime d, φ z ≠ 0 → z.1 ∈ V)
    (hχV : ∀ t ∈ V, χ t = 1) (z : SpaceTime d) :
    φ z * deriv (fun t => η t * χ t) z.1 = φ z * deriv η z.1 := by
  by_cases hz : φ z = 0
  · simp [hz]
  have hlocal : (fun t => η t * χ t) =ᶠ[𝓝 z.1] η := by
    filter_upwards [hV.mem_nhds (hφV z hz)] with t ht
    simp [hχV t ht]
  rw [hlocal.deriv_eq]

open scoped ContDiff in
/-- A cutoff equal to one near a field's temporal support does not change
its weak derivative on the original interval. -/
theorem HasWeakTimeDerivative.cutoff_on_support
    (J : Set ℝ)
    (φ φt : SpaceTime d → ℝ) (h : HasWeakTimeDerivative J φ φt)
    (χ : ℝ → ℝ) (hχdiff : ContDiff ℝ ∞ χ)
    (hχrange : Set.range χ ⊆ Set.Icc 0 1)
    (V : Set ℝ) (hV : IsOpen V)
    (hφV : ∀ z : SpaceTime d, φ z ≠ 0 → z.1 ∈ V)
    (hχV : ∀ t ∈ V, χ t = 1) :
    HasWeakTimeDerivative J φ (fun z => χ z.1 * φt z) := by
  have hχmeas : Measurable (fun z : SpaceTime d => χ z.1) :=
    hχdiff.continuous.measurable.comp measurable_fst
  have hcutMeas : AEStronglyMeasurable (fun z => χ z.1 * φt z)
      ((volume : Measure (SpaceTime d)).restrict (J ×ˢ Set.univ)) :=
    hχmeas.aestronglyMeasurable.mul h.2.1.aestronglyMeasurable
  have hcutLp : MemLp (fun z => χ z.1 * φt z) 2
      ((volume : Measure (SpaceTime d)).restrict (J ×ˢ Set.univ)) := by
    apply h.2.1.of_le hcutMeas
    filter_upwards [] with z
    have hχ := hχrange ⟨z.1, rfl⟩
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ.1]
    exact mul_le_of_le_one_left (abs_nonneg (φt z)) hχ.2
  refine ⟨h.1, hcutLp, ?_⟩
  intro η hη hsupp htsupp
  have hηχdiff : ContDiff ℝ ∞ (fun t => η t * χ t) := hη.mul hχdiff
  have hηχsupp : HasCompactSupport (fun t => η t * χ t) :=
    hsupp.mul_right
  have hηχtsupp : tsupport (fun t => η t * χ t) ⊆ J :=
    (tsupport_mul_subset_left).trans htsupp
  filter_upwards [h.2.2 (fun t => η t * χ t) hηχdiff hηχsupp hηχtsupp]
    with x hx
  calc
    (∫ t in J, φ (t, x) * deriv η t) =
        ∫ t in J, φ (t, x) * deriv (fun r => η r * χ r) t := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact (time_cutoff_deriv_mul_on_support φ χ η V hV hφV hχV (t, x)).symm
    _ = -(∫ t in J, φt (t, x) * (η t * χ t)) := hx
    _ = -(∫ t in J, (χ t * φt (t, x)) * η t) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      ring

/-- A field that vanishes outside a smaller time interval inherits its
space-time L² membership on the larger interval. -/
theorem memLp_extend_time_of_zero_outside
    (I J : Set ℝ) (hJ : IsOpen J) (hJI : J ⊆ I)
    (g : SpaceTime d → ℝ)
    (hg : MemLp g 2
      ((volume : Measure (SpaceTime d)).restrict (J ×ˢ Set.univ)))
    (hzero : ∀ z : SpaceTime d, z.1 ∉ J → g z = 0) :
    MemLp g 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
  have hmeasure :
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)).restrict
        (J ×ˢ Set.univ) =
      (volume : Measure (SpaceTime d)).restrict (J ×ˢ Set.univ) := by
    rw [Measure.restrict_restrict
      (hJ.measurableSet.prod MeasurableSet.univ)]
    congr 1
    ext z
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
    exact ⟨And.left, fun hj => ⟨hj, hJI hj⟩⟩
  have hind : (J ×ˢ (Set.univ : Set (Space d))).indicator g = g := by
    funext z
    by_cases hz : z.1 ∈ J
    · simp [Set.indicator, hz]
    · simp [Set.indicator, hz, hzero z hz]
  have hmem : MemLp ((J ×ˢ (Set.univ : Set (Space d))).indicator g) 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    apply (memLp_indicator_iff_restrict
      (hJ.measurableSet.prod MeasurableSet.univ).nullMeasurableSet).2
    simpa only [hmeasure] using hg
  rwa [hind] at hmem

open scoped ContDiff in
/-- A compactly time-supported weak derivative extends to a larger open
interval by a smooth cutoff; it agrees with the original derivative on the
smaller interval. -/
theorem HasWeakTimeDerivative.extend_interval_of_time_cutoff
    (I J : Set ℝ) (hI : IsOpen I) (hJ : IsOpen J) (hJI : J ⊆ I)
    (φ φt : SpaceTime d → ℝ) (h : HasWeakTimeDerivative J φ φt)
    (hφsupport : tsupport φ ⊆ J ×ˢ Set.univ)
    (χ : ℝ → ℝ) (hχdiff : ContDiff ℝ ∞ χ)
    (hχrange : Set.range χ ⊆ Set.Icc 0 1)
    (hχsupport : tsupport χ ⊆ J)
    (V : Set ℝ) (hV : IsOpen V)
    (hφV : ∀ z : SpaceTime d, φ z ≠ 0 → z.1 ∈ V)
    (hχV : ∀ t ∈ V, χ t = 1) :
    HasWeakTimeDerivative I φ (fun z => χ z.1 * φt z) ∧
      φt =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ Set.univ)]
        (fun z => χ z.1 * φt z) := by
  have hcutJ := HasWeakTimeDerivative.cutoff_on_support J φ φt h
    χ hχdiff hχrange V hV hφV hχV
  have hEq := HasWeakTimeDerivative.unique J hJ φ φt
    (fun z => χ z.1 * φt z) h hcutJ
  have hφzero (z : SpaceTime d) (hz : z.1 ∉ J) : φ z = 0 := by
    by_contra hne
    exact hz (hφsupport (subset_tsupport φ
      (show z ∈ Function.support φ from hne))).1
  have hcutzero (z : SpaceTime d) (hz : z.1 ∉ J) :
      χ z.1 * φt z = 0 := by
    have hχzero : χ z.1 = 0 := by
      by_contra hne
      exact hz (hχsupport (subset_tsupport χ
        (show z.1 ∈ Function.support χ from hne)))
    simp [hχzero]
  have hφLpI := memLp_extend_time_of_zero_outside I J hJ hJI φ
    h.1 hφzero
  have hcutLpI := memLp_extend_time_of_zero_outside I J hJ hJI
    (fun z => χ z.1 * φt z) hcutJ.2.1 hcutzero
  refine ⟨⟨hφLpI, hcutLpI, ?_⟩, hEq⟩
  intro η hη hsupp htsupp
  have hηχdiff : ContDiff ℝ ∞ (fun t => η t * χ t) := hη.mul hχdiff
  have hηχsupp : HasCompactSupport (fun t => η t * χ t) :=
    hsupp.mul_right
  have hηχtsupp : tsupport (fun t => η t * χ t) ⊆ J :=
    (tsupport_mul_subset_right).trans hχsupport
  filter_upwards [h.2.2 (fun t => η t * χ t) hηχdiff hηχsupp hηχtsupp]
    with x hx
  have hleft : (∫ t in I, φ (t, x) * deriv η t) =
      ∫ t in J, φ (t, x) * deriv η t := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      hI.measurableSet.nullMeasurableSet hJI
    filter_upwards [] with t ht
    simp [hφzero (t, x) ht.2]
  have hright : (∫ t in I, (χ t * φt (t, x)) * η t) =
      ∫ t in J, (χ t * φt (t, x)) * η t := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      hI.measurableSet.nullMeasurableSet hJI
    filter_upwards [] with t ht
    simp [hcutzero (t, x) ht.2]
  rw [hleft, hright]
  calc
    (∫ t in J, φ (t, x) * deriv η t) =
        ∫ t in J, φ (t, x) * deriv (fun r => η r * χ r) t := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact (time_cutoff_deriv_mul_on_support φ χ η V hV hφV hχV (t, x)).symm
    _ = -(∫ t in J, φt (t, x) * (η t * χ t)) := hx
    _ = -(∫ t in J, (χ t * φt (t, x)) * η t) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      ring

/-- A public test on a smaller open time interval extends as a legal test on
the larger interval, with an a.e.-equal derivative on the smaller interval
and a derivative that vanishes outside it. -/
theorem IsWeakTestFunction.extend_interval (s : ℝ)
    (I J : Set ℝ) (D : Set (Space d))
    (hI : IsOpen I) (hJ : IsOpen J) (hJI : J ⊆ I)
    (hD : IsOpen D) (φ φt : SpaceTime d → ℝ)
    (hφ : IsWeakTestFunction s J D φ φt) :
    ∃ φtI : SpaceTime d → ℝ,
      IsWeakTestFunction s I D φ φtI ∧
      φt =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ Set.univ)] φtI ∧
      (∀ z : SpaceTime d, z.1 ∉ J → φtI z = 0) := by
  obtain ⟨χ, hχdiff, hχrange, _, hχsupport,
    V, hV, hφV, hχV⟩ :=
    IsWeakTestFunction.exists_smooth_time_cutoff s J D φ φt hJ hφ
  let φtI : SpaceTime d → ℝ := fun z => χ z.1 * φt z
  have hderiv := HasWeakTimeDerivative.extend_interval_of_time_cutoff
    I J hI hJ hJI φ φt hφ.1 hφ.2.2.2.1
    χ hχdiff hχrange hχsupport V hV hφV hχV
  have hφzero (z : SpaceTime d) (hz : z.1 ∉ J) : φ z = 0 := by
    by_contra hne
    exact hz (hφ.2.2.2.1 (subset_tsupport φ
      (show z ∈ Function.support φ from hne))).1
  have hφzeroI : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Dᶜ)] 0 := by
    have hJzero : ∀ᵐ z ∂(volume : Measure (SpaceTime d)),
        z ∈ J ×ˢ Dᶜ → φ z = 0 :=
      (ae_restrict_iff' (hJ.measurableSet.prod hD.measurableSet.compl)).1
        hφ.2.1
    apply (ae_restrict_iff' (hI.measurableSet.prod hD.measurableSet.compl)).2
    filter_upwards [hJzero] with z hz hzI
    by_cases hzJ : z.1 ∈ J
    · exact hz ⟨hzJ, hzI.2⟩
    · exact hφzero z hzJ
  let F : ℝ → ℝ≥0∞ := fun t =>
    fractionalEnergy s Set.univ Set.univ (fun x => φ (t, x))
  have hFzero (t : ℝ) (ht : t ∉ J) : F t = 0 := by
    have hsection : (fun x => φ (t, x)) = (fun _ => 0) := by
      funext x
      exact hφzero (t, x) ht
    simp [F, fractionalEnergy, hφzero (t, _) ht]
  have hFsupp : Function.support F ⊆ J := by
    intro t ht
    by_contra hnot
    exact ht (hFzero t hnot)
  have henergyI : (∫⁻ t in I, F t) < ∞ := by
    rw [setLIntegral_eq_of_support_subset (hFsupp.trans hJI)]
    have henergyJ := hφ.2.2.2.2
    change (∫⁻ t in J, F t) < ∞ at henergyJ
    rwa [setLIntegral_eq_of_support_subset hFsupp] at henergyJ
  have hsupportI : tsupport φ ⊆ I ×ˢ Set.univ :=
    hφ.2.2.2.1.trans (Set.prod_mono hJI (Subset.rfl))
  refine ⟨φtI, ⟨hderiv.1, hφzeroI, hφ.2.2.1,
    hsupportI, henergyI⟩, hderiv.2, ?_⟩
  intro z hz
  have hχzero : χ z.1 = 0 := by
    by_contra hne
    exact hz (hχsupport (subset_tsupport χ
      (show z.1 ∈ Function.support χ from hne)))
  simp [φtI, hχzero]

/-- Restrict a public weak solution to a smaller open time interval. The
compactly supported test is extended with its genuine weak derivative before
the original equation is applied. -/
theorem IsWeakSolution.restrict_time (s : ℝ) (K : Kernel d)
    (I J : Set ℝ) (D : Set (Space d))
    (u f : SpaceTime d → ℝ) (h : IsWeakSolution s K I D u f)
    (hJ : IsOpen J) (hJI : J ⊆ I) :
    IsWeakSolution s K J D u f := by
  rcases IsWeakSolution.restrict_data s K I J D D u f h hJ hJI
    h.2.1 Subset.rfl with
    ⟨_, hD, hDb, hmeasU, hmeasF, hinfty, htwo,
      henergy, htail⟩
  refine ⟨hJ, hD, hDb, hmeasU, hmeasF, hinfty, htwo,
    henergy, htail, ?_⟩
  intro φ φt hφ
  obtain ⟨φtI, hφI, hφtEq, hφtZero⟩ :=
    IsWeakTestFunction.extend_interval s I J D h.1 hJ hJI hD φ φt hφ
  rcases h.2.2.2.2.2.2.2.2.2 φ φtI hφI with
    ⟨hpairUI, hpairFI, htripleI, heqI⟩
  have hJD : J ×ˢ D ⊆ I ×ˢ D := Set.prod_mono hJI (Subset.rfl)
  have hJE : J ×ˢ (Set.univ : Set (Space d × Space d)) ⊆
      I ×ˢ Set.univ := Set.prod_mono hJI (Subset.rfl)
  have hpairUIJ : Integrable (fun z => u z * φtI z)
      (volume.restrict (J ×ˢ D)) :=
    hpairUI.mono_measure (Measure.restrict_mono_set _ hJD)
  have hφtEqD : φt =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (J ×ˢ D)] φtI :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono_right (fun _ _ => Set.mem_univ _)) hφtEq
  have hpairEq : (fun z => u z * φtI z) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (J ×ˢ D)]
      (fun z => u z * φt z) := by
    filter_upwards [hφtEqD] with z hz
    rw [hz]
  have hpairUJ : Integrable (fun z => u z * φt z)
      (volume.restrict (J ×ˢ D)) := hpairUIJ.congr hpairEq
  have hpairFJ : Integrable (fun z => f z * φ z)
      (volume.restrict (J ×ˢ D)) :=
    hpairFI.mono_measure (Measure.restrict_mono_set _ hJD)
  have htripleJ : Integrable
      (fun z : ℝ × Space d × Space d =>
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
            (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (J ×ˢ Set.univ)) :=
    htripleI.mono_measure (Measure.restrict_mono_set _ hJE)
  have hφzero (t : ℝ) (ht : t ∉ J) (x : Space d) : φ (t, x) = 0 := by
    by_contra hne
    exact ht (hφ.2.2.2.1 (subset_tsupport φ
      (show (t, x) ∈ Function.support φ from hne))).1
  have hIntU : (∫ t in I, ∫ x in D, u (t, x) * φtI (t, x)) =
      ∫ t in J, ∫ x in D, u (t, x) * φtI (t, x) := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      h.1.measurableSet.nullMeasurableSet hJI
    filter_upwards [] with t ht
    simp [fun x => hφtZero (t, x) ht.2]
  have hIntF : (∫ t in I, ∫ x in D, f (t, x) * φ (t, x)) =
      ∫ t in J, ∫ x in D, f (t, x) * φ (t, x) := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      h.1.measurableSet.nullMeasurableSet hJI
    filter_upwards [] with t ht
    simp [hφzero t ht.2]
  have hIntE : (∫ t in I, energyForm K t (fun x => u (t, x))
      (fun x => φ (t, x))) =
      ∫ t in J, energyForm K t (fun x => u (t, x))
        (fun x => φ (t, x)) := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      h.1.measurableSet.nullMeasurableSet hJI
    filter_upwards [] with t ht
    have hzero : (fun x => φ (t, x)) = (fun _ => 0) := by
      funext x
      exact hφzero t ht.2 x
    simp [energyForm, hφzero t ht.2]
  have hIntDeriv : (∫ t in J, ∫ x in D, u (t, x) * φtI (t, x)) =
      ∫ t in J, ∫ x in D, u (t, x) * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [ae_slices_of_ae_spacetime_restrict hφtEqD] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  refine ⟨hpairUJ, hpairFJ, htripleJ, ?_⟩
  rw [hIntU, hIntF, hIntE] at heqI
  rwa [hIntDeriv] at heqI

/-- Restriction to smaller open time and space sets preserves every clause of
the public weak-solution predicate and its inherited local-energy witness. -/
theorem IsWeakSolution.restrict (s : ℝ) (K : Kernel d)
    (I J : Set ℝ) (D E : Set (Space d))
    (u f : SpaceTime d → ℝ) (h : IsWeakSolution s K I D u f)
    (hJ : IsOpen J) (hJI : J ⊆ I)
    (hE : IsOpen E) (hED : E ⊆ D) :
    IsWeakSolution s K J E u f :=
  IsWeakSolution.restrict_time s K I J E u f
    (IsWeakSolution.restrict_space s K I D E u f h hE hED) hJ hJI

end MathLeanDirichletHeatKernelBounds.Internal
