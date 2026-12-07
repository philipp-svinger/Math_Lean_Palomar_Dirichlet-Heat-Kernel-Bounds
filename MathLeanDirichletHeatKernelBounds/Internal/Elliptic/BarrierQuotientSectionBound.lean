/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SectionMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! An actual expansion remainder bounds sections of the actual quotient. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Bound the actual quotient section error about a chosen reference
coefficient by the integral of the inverse distance. -/
theorem ae_barrier_quotient_sub_const_section_le_of_remainder
    {d : ℕ} {s t₀ ρ b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (q : ℝ) :
    let I := backwardInterval s t₀ ρ
    let D := Ω ∩ ball x₀ ρ
    let Q := I ×ˢ D
    let v (z : SpaceTime d) := u z / ψ z.2
    IntegrableOn v Q volume →
    IntegrableOn (fun x => boundaryDistance Ω x ^ (-s)) D volume →
    (∀ x ∈ D, b * boundaryDistance Ω x ^ s ≤ ψ x) →
    (∀ᵐ z ∂volume.restrict Q, |u z - q * ψ z.2| ≤ A) →
    ∀ᵐ t ∂volume.restrict I,
      (∫ x in D, |v (t, x) - q|) ≤ (A / b) * ∫ x in D, boundaryDistance Ω x ^ (-s) := by
  intro I D Q v hv hMoment hΨ hRem
  have hDs : IsOpen D := hΩ.inter isOpen_ball
  have hDf : (volume : Measure (Space d)) D ≠ ∞ :=
    ((measure_mono (show D ⊆ ball x₀ ρ from inter_subset_right)).trans_lt measure_ball_lt_top).ne
  have hvProd : Integrable v ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hv
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDf
  filter_upwards [hvProd.prod_right_ae, ae_slices_of_ae_spacetime_restrict hRem] with t hvt hrt
  calc
    (∫ x in D, |v (t, x) - q|) ≤
        ∫ x in D, (A / b) * boundaryDistance Ω x ^ (-s) := by
      apply integral_mono_ae (hvt.sub (integrable_const q)).abs (hMoment.const_mul _)
      filter_upwards [ae_restrict_mem hDs.measurableSet, hrt] with x hx hBound
      have hDepth := boundaryDistance_pos hΩ hΩc hx.1
      have hPow : 0 < b * boundaryDistance Ω x ^ s :=
        mul_pos hb (Real.rpow_pos_of_pos hDepth _)
      have hp : 0 < ψ x := hPow.trans_le (hΨ x hx)
      have he : v (t, x) - q = (u (t, x) - q * ψ x) / ψ x := by
        dsimp [v]
        field_simp [hp.ne']
      change |v (t, x) - q| ≤ (A / b) * boundaryDistance Ω x ^ (-s)
      rw [he, abs_div, abs_of_pos hp]
      calc
        _ ≤ A / ψ x := div_le_div_of_nonneg_right hBound hp.le
        _ ≤ A / (b * boundaryDistance Ω x ^ s) := div_le_div_of_nonneg_left hA hPow (hΨ x hx)
        _ = _ := by rw [Real.rpow_neg hDepth.le, div_mul_eq_div_div, div_eq_mul_inv (A / b)]
    _ = _ := integral_const_mul _ _

/-- Divide the actual expansion error by the positive barrier, pay for its
inverse by the distance moment, then pass to the actual spacetime mean on
the product. -/
theorem ae_barrier_quotient_section_le_of_remainder_of_mem_closure
    {d : ℕ} {s t₀ ρ b A : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (hA : 0 ≤ A)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (x₀ : Space d) (hx₀ : x₀ ∈ closure Ω) (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (q : ℝ) :
    let I := backwardInterval s t₀ ρ
    let D := Ω ∩ ball x₀ ρ
    let Q := I ×ˢ D
    let v (z : SpaceTime d) := u z / ψ z.2
    IntegrableOn v Q volume →
    IntegrableOn (fun x => boundaryDistance Ω x ^ (-s)) D volume →
    (∀ x ∈ D, b * boundaryDistance Ω x ^ s ≤ ψ x) →
    (∀ᵐ z ∂volume.restrict Q, |u z - q * ψ z.2| ≤ A) →
    ∀ᵐ t ∂volume.restrict I,
      (∫ x in D, |v (t, x) - (⨍ z in Q, v z ∂volume)|) ≤
        2 * ((A / b) * ∫ x in D, boundaryDistance Ω x ^ (-s)) := by
  intro I D Q v hv hMoment hΨ hRem
  have hIs : IsOpen I := isOpen_Ioo
  have hDs : IsOpen D := hΩ.inter isOpen_ball
  have ht : t₀ - ρ ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hρ _)
  have hIp : (volume : Measure ℝ) I ≠ 0 :=
    hIs.measure_ne_zero _ (nonempty_Ioo.mpr ht)
  have hIf : (volume : Measure ℝ) I ≠ ∞ := measure_Ioo_lt_top.ne
  have hD_nonempty : D.Nonempty := by
    obtain ⟨x, hxΩ, hxNear⟩ := (Metric.mem_closure_iff.mp hx₀) ρ hρ
    exact ⟨x, hxΩ, by simpa only [mem_ball, dist_comm] using hxNear⟩
  have hDp : (volume : Measure (Space d)) D ≠ 0 := hDs.measure_ne_zero _ hD_nonempty
  have hDf : (volume : Measure (Space d)) D ≠ ∞ :=
    ((measure_mono (show D ⊆ ball x₀ ρ from inter_subset_right)).trans_lt measure_ball_lt_top).ne
  exact ae_integral_abs_sub_spacetime_average_le_twice_section_error I D hIp hIf hDp hDf v hv q _
    (ae_barrier_quotient_sub_const_section_le_of_remainder hb hA Ω hΩ hΩc x₀ u ψ q
      hv hMoment hΨ hRem)

/-- The interior-center export is a specialization of the reusable
closure-center section estimate. -/
theorem ae_barrier_quotient_section_le_of_remainder
    {d : ℕ} {s t₀ ρ b A : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (hA : 0 ≤ A)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (x₀ : Space d) (hx₀ : x₀ ∈ Ω) (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (q : ℝ) :
    let I := backwardInterval s t₀ ρ
    let D := Ω ∩ ball x₀ ρ
    let Q := I ×ˢ D
    let v (z : SpaceTime d) := u z / ψ z.2
    IntegrableOn v Q volume →
    IntegrableOn (fun x => boundaryDistance Ω x ^ (-s)) D volume →
    (∀ x ∈ D, b * boundaryDistance Ω x ^ s ≤ ψ x) →
    (∀ᵐ z ∂volume.restrict Q, |u z - q * ψ z.2| ≤ A) →
    ∀ᵐ t ∂volume.restrict I,
      (∫ x in D, |v (t, x) - (⨍ z in Q, v z ∂volume)|) ≤
        2 * ((A / b) * ∫ x in D, boundaryDistance Ω x ^ (-s)) := by
  intro I D Q v hv hMoment hΨ hRem
  exact ae_barrier_quotient_section_le_of_remainder_of_mem_closure hρ hb hA Ω hΩ hΩc
    x₀ (subset_closure hx₀) u ψ q hv hMoment hΨ hRem

/-- The same remainder controls the actual spacetime quotient mean
relative to its reference coefficient. -/
theorem barrier_quotient_average_sub_le_of_remainder
    {d : ℕ} {s t₀ ρ b A : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (hA : 0 ≤ A)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (x₀ : Space d) (hx₀ : x₀ ∈ Ω) (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (q : ℝ) :
    let I := backwardInterval s t₀ ρ
    let D := Ω ∩ ball x₀ ρ
    let Q := I ×ˢ D
    let v (z : SpaceTime d) := u z / ψ z.2
    IntegrableOn v Q volume →
    IntegrableOn (fun x => boundaryDistance Ω x ^ (-s)) D volume →
    (∀ x ∈ D, b * boundaryDistance Ω x ^ s ≤ ψ x) →
    (∀ᵐ z ∂volume.restrict Q, |u z - q * ψ z.2| ≤ A) →
    (volume : Measure (Space d)).real D * |(⨍ z in Q, v z ∂volume) - q| ≤
      (A / b) * ∫ x in D, boundaryDistance Ω x ^ (-s) := by
  intro I D Q v hv hMoment hΨ hRem
  have hIs : IsOpen I := isOpen_Ioo
  have hDs : IsOpen D := hΩ.inter isOpen_ball
  have ht : t₀ - ρ ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hρ _)
  have hIp : (volume : Measure ℝ) I ≠ 0 :=
    hIs.measure_ne_zero _ (nonempty_Ioo.mpr ht)
  have hIf : (volume : Measure ℝ) I ≠ ∞ := measure_Ioo_lt_top.ne
  have hDp : (volume : Measure (Space d)) D ≠ 0 :=
    hDs.measure_ne_zero _ ⟨x₀, hx₀, mem_ball_self hρ⟩
  have hDf : (volume : Measure (Space d)) D ≠ ∞ :=
    ((measure_mono (show D ⊆ ball x₀ ρ from inter_subset_right)).trans_lt measure_ball_lt_top).ne
  exact spatial_measure_mul_abs_spacetime_average_sub_le_of_sections I D hIp hIf hDp hDf
    v hv q _ (ae_barrier_quotient_sub_const_section_le_of_remainder hb hA Ω hΩ hΩc x₀ u ψ q
      hv hMoment hΨ hRem)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
