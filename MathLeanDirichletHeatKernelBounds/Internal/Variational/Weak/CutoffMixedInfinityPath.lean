/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing

/-! An actual bounded spatial cutoff inherits the mixed L∞L² bound from the
original function on the part of its support inside the zero-exterior domain.
The energy-path adapter is conditional on an already supplied actual HsZero
path and its full-space representative. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

/-- The actual cutoff has global mixed L∞L² norm at most the original
mixed norm on the zero-exterior domain. No global norm or integrability
assumption on the original function is needed. -/
theorem mixedLpNorm_ballCutoff_mul_le
    {d : ℕ} (I : Set ℝ) (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (x₀ : Space d) (R : ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (η : Space d → ℝ) (hη : Measurable η)
    (hηbound : ∀ x, ‖η x‖ ≤ 1)
    (hηzero : ∀ x, x ∉ Metric.ball x₀ R → η x = 0) :
    mixedLpNorm ∞ 2 I (Set.univ : Set (Space d))
        (fun z => η z.2 * u z) ≤
      mixedLpNorm ∞ 2 I (Ω ∩ Metric.ball x₀ R) u := by
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let bad : Set (Space d) := Metric.ball x₀ R \ Ω
  let cutoff : SpaceTime d → ℝ := fun z => η z.2 * u z
  let domainField : SpaceTime d → ℝ := fun z =>
    D.indicator (fun x => η x * u (z.1, x)) z.2
  have hball : MeasurableSet (Metric.ball x₀ R : Set (Space d)) :=
    Metric.isOpen_ball.measurableSet
  have hbad : MeasurableSet bad := by
    dsimp [bad]
    exact hball.diff hΩ
  have hD : MeasurableSet D := by
    dsimp [D]
    exact hΩ.inter hball
  have hzeroSlices :=
    ae_slices_of_ae_spacetime_restrict (I := I) (D := bad) hzero
  have hcutoffEqDomain : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => cutoff (t, x)) =ᵐ[volume]
        (fun x => domainField (t, x)) := by
    filter_upwards [hzeroSlices] with t ht
    have huBad : ∀ᵐ x ∂(volume : Measure (Space d)),
        x ∈ bad → u (t, x) = 0 := (ae_restrict_iff' hbad).mp ht
    filter_upwards [huBad] with x hx
    by_cases hxD : x ∈ D
    · simp [cutoff, domainField, D, hxD]
    · by_cases hxBall : x ∈ Metric.ball x₀ R
      · have hxNotΩ : x ∉ Ω := by
          intro hxΩ'
          exact hxD ⟨hxΩ', hxBall⟩
        have hu0 := hx ⟨hxBall, hxNotΩ⟩
        simp [cutoff, domainField, D, hxD, hu0]
      · simp [cutoff, domainField, D, hxD, hηzero x hxBall]
  have hglobalCutoff :
      mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) cutoff =
        mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) domainField :=
    mixedLpNorm_congr_ae_slices ∞ 2 I Set.univ
      (by simpa only [Measure.restrict_univ] using hcutoffEqDomain)
  have hdomainZero : domainField =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 := by
    have hcomplementSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, x ∈ Dᶜ := by
      filter_upwards [] with t
      exact ae_restrict_mem hD.compl
    have hcomplement : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ Dᶜ), z.2 ∈ Dᶜ := by
      rw [spacetime_restrict_eq_prod]
      rw [Measure.ae_prod_iff_ae_ae (measurable_snd hD.compl)]
      exact hcomplementSlices
    filter_upwards [hcomplement] with z hz
    have hzD : z.2 ∉ D := by simpa using hz
    simp [domainField, hzD]
  have hglobalDomain :=
    mixedLpNorm_univ_eq_of_zero_exterior ∞ 2 I D hD domainField hdomainZero
  have hlocalDomain :
      mixedLpNorm ∞ 2 I D domainField = mixedLpNorm ∞ 2 I D cutoff := by
    apply mixedLpNorm_congr_ae_slices
    filter_upwards [] with t
    filter_upwards [ae_restrict_mem hD] with x hx
    simp [domainField, cutoff, hx]
  have huD : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
    hu.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Subset.rfl : I ⊆ I) (Set.subset_univ D)) le_rfl)
  have hlocalCutoffNorm : mixedLpNorm ∞ 2 I D cutoff ≤ mixedLpNorm ∞ 2 I D u := by
    simpa only [cutoff] using
      (mixedLpNorm_spatial_mul_restrict_le
        (d := d) (q := ∞) (r := 2) (I := I) (D := D) (E := D)
        hD (Set.Subset.rfl : D ⊆ D) η hη
        (fun x _ => hηbound x) u huD).2
  change mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) cutoff ≤
    mixedLpNorm ∞ 2 I D u
  calc
    mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) cutoff =
        mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) domainField := hglobalCutoff
    _ = mixedLpNorm ∞ 2 I D domainField := hglobalDomain
    _ = mixedLpNorm ∞ 2 I D cutoff := hlocalDomain
    _ ≤ mixedLpNorm ∞ 2 I D u := hlocalCutoffNorm

/-- Finiteness of the original mixed L∞L² norm on the zero-exterior domain
implies finiteness of the actual global cutoff norm. -/
theorem mixedLpNorm_ballCutoff_mul_lt_top
    {d : ℕ} (I : Set ℝ) (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (x₀ : Space d) (R : ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (η : Space d → ℝ) (hη : Measurable η)
    (hηbound : ∀ x, ‖η x‖ ≤ 1)
    (hηzero : ∀ x, x ∉ Metric.ball x₀ R → η x = 0)
    (hfinite : mixedLpNorm ∞ 2 I (Ω ∩ Metric.ball x₀ R) u < ∞) :
    mixedLpNorm ∞ 2 I (Set.univ : Set (Space d))
      (fun z => η z.2 * u z) < ∞ := by
  exact lt_of_le_of_lt
    (mixedLpNorm_ballCutoff_mul_le I Ω hΩ x₀ R u hu hzero η hη hηbound hηzero)
    hfinite

/-- Representation of a cutoff path in the zero-exterior energy space, with the local mixed norm
controlling its time-essential-supremum L² bound. -/
theorem parabolicEnergy_ballCutoff_of_representative
    {d : ℕ} {s : ℝ} (I : Set ℝ) (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (x₀ : Space d) (R : ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (η : Space d → ℝ) (hη : Measurable η)
    (hηbound : ∀ x, ‖η x‖ ≤ 1)
    (hηzero : ∀ x, x ∉ Metric.ball x₀ R → η x = 0) :
    let D := Ω ∩ Metric.ball x₀ R
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (W : Lp (HsZero d s D) 2 (volume.restrict I)),
    (∀ᵐ t ∂volume.restrict I,
      (parabolicEnergyInclusion d s D (W t) : Space d → ℝ) =ᵐ[volume]
        (fun x => η x * u (t, x))) →
    mixedLpNorm ∞ 2 I D u < ∞ →
    ∃ U : ParabolicEnergy d s D I,
      U.val.1 = W ∧ ParabolicEnergy.Represents U (fun z => η z.2 * u z) := by
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  change ∀ (W : Lp (HsZero d s D) 2 (volume.restrict I)),
    (∀ᵐ t ∂volume.restrict I,
      (parabolicEnergyInclusion d s D (W t) : Space d → ℝ) =ᵐ[volume]
        (fun x => η x * u (t, x))) →
    mixedLpNorm ∞ 2 I D u < ∞ →
    ∃ U : ParabolicEnergy d s D I,
      U.val.1 = W ∧ ParabolicEnergy.Represents U (fun z => η z.2 * u z)
  intro W hrep hfinite
  let cutoff : SpaceTime d → ℝ := fun z => η z.2 * u z
  have hηst : AEStronglyMeasurable (fun z : SpaceTime d => η z.2)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) :=
    (hη.comp measurable_snd).aestronglyMeasurable
  have hcutoffMeas : AEStronglyMeasurable cutoff
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    simpa only [cutoff, Pi.mul_def] using hηst.mul hu
  have hcutoffFinite : mixedLpNorm ∞ 2 I Set.univ cutoff < ∞ :=
    lt_of_le_of_lt
      (mixedLpNorm_ballCutoff_mul_le I Ω hΩ x₀ R u hu hzero η hη hηbound hηzero)
      hfinite
  change ∃ U : EnergyIntersection (parabolicEnergyInclusion d s D) I,
    U.val.1 = W ∧ EnergyIntersection.Represents (parabolicEnergyInclusion d s D) U cutoff
  exact EnergyIntersection.of_representative
    (d := d) (V := HsZero d s D) (I := I)
    (parabolicEnergyInclusion d s D) W cutoff hcutoffMeas hrep hcutoffFinite

end MathLeanDirichletHeatKernelBounds.Internal.Variational
