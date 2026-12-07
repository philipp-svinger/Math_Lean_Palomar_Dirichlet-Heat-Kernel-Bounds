/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev

/-! The sharp ball cutoff has the same global mixed norm as the original
field restricted to the domain where that field may be nonzero. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

/-- A sharp spatial ball cutoff has the mixed norm of the original field on
the part of the ball inside its domain, provided the field vanishes a.e. on
the remainder of the ball. This is the global temporal L∞ spatial L² norm
and does not require measurability of the time set or original function. -/
theorem mixedLpNorm_sharp_ball_cutoff_eq_of_zero_exterior
    {d : ℕ} (I : Set ℝ) (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (R : ℝ) (x₀ : Space d) (u : SpaceTime d → ℝ)
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Metric.ball x₀ R \ Ω))] 0) :
    mixedLpNorm ∞ 2 I (Set.univ : Set (Space d))
        (fun z => (Metric.ball x₀ R).indicator (fun x => u (z.1, x)) z.2) =
      mixedLpNorm ∞ 2 I (Ω ∩ Metric.ball x₀ R) u := by
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let bad : Set (Space d) := Metric.ball x₀ R \ Ω
  let cutoff : SpaceTime d → ℝ := fun z =>
    (Metric.ball x₀ R).indicator (fun x => u (z.1, x)) z.2
  let domainField : SpaceTime d → ℝ := fun z =>
    D.indicator (fun x => u (z.1, x)) z.2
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
      (fun x => cutoff (t, x)) =ᵐ[volume] (fun x => domainField (t, x)) := by
    filter_upwards [hzeroSlices] with t ht
    have huBad : ∀ᵐ x ∂(volume : Measure (Space d)),
        x ∈ bad → u (t, x) = 0 := (ae_restrict_iff' hbad).mp ht
    filter_upwards [huBad] with x hx
    by_cases hxD : x ∈ D
    · have hxD' : x ∈ Ω ∩ Metric.ball x₀ R := hxD
      have hxBall : x ∈ Metric.ball x₀ R := hxD'.2
      simp [cutoff, domainField, D, hxD, hxBall]
    · by_cases hxBall : x ∈ Metric.ball x₀ R
      · have hxNotΩ : x ∉ Ω := by
          intro hxΩ
          exact hxD ⟨hxΩ, hxBall⟩
        have hu0 := hx ⟨hxBall, hxNotΩ⟩
        simp [cutoff, domainField, D,
          hxD, hxBall, hu0]
      · simp [cutoff, domainField, D, hxD, hxBall]
  have hglobalCutoff :
      mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) cutoff =
        mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) domainField :=
    mixedLpNorm_congr_ae_slices ∞ 2 I Set.univ
      (by simpa only [Measure.restrict_univ] using hcutoffEqDomain)
  have hdomainZero : domainField =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Dᶜ)] 0 := by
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
      mixedLpNorm ∞ 2 I D domainField = mixedLpNorm ∞ 2 I D u := by
    apply mixedLpNorm_congr_ae_slices
    filter_upwards [] with t
    filter_upwards [ae_restrict_mem hD] with x hx
    simp [domainField, hx]
  change mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) cutoff =
    mixedLpNorm ∞ 2 I D u
  calc
    mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) cutoff =
        mixedLpNorm ∞ 2 I (Set.univ : Set (Space d)) domainField := hglobalCutoff
    _ = mixedLpNorm ∞ 2 I D domainField := hglobalDomain
    _ = mixedLpNorm ∞ 2 I D u := hlocalDomain

end MathLeanDirichletHeatKernelBounds.Internal.Interior
