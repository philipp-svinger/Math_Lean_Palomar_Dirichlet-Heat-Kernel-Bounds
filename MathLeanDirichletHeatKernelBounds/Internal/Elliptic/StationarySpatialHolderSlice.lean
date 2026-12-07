/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Extract a spatial representative from a stationary spacetime representative.
This is a measure-theoretic leaf; the PDE estimate is supplied separately. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set

/-- Select an actual good time slice, rather than taking an exceptional endpoint
of a spacetime almost-everywhere representative. -/
theorem exists_stationary_spatial_holder_slice
    {d : ℕ} {a b R A gamma : ℝ} (hab : a < b) (x₀ : Space d)
    (f : Space d → ℝ)
    (v : {z : SpaceTime d // z ∈ Ioc a b ×ˢ Metric.ball x₀ R} → ℝ)
    (hv : Continuous v)
    (hae : ∀ᵐ z : {z : SpaceTime d // z ∈ Ioc a b ×ˢ Metric.ball x₀ R}
      ∂(volume : Measure (SpaceTime d)).comap Subtype.val, f z.val.2 = v z)
    (hbound : ∀ t (ht : t ∈ Ioc a b),
      ∀ x (hx : x ∈ Metric.ball x₀ R), ∀ y (hy : y ∈ Metric.ball x₀ R),
      |v ⟨(t, x), ht, hx⟩ - v ⟨(t, y), ht, hy⟩| ≤ A * ‖x - y‖ ^ gamma) :
    ∃ w : {x : Space d // x ∈ Metric.ball x₀ R} → ℝ,
      Continuous w ∧
      (∀ᵐ x : {x : Space d // x ∈ Metric.ball x₀ R}
        ∂(volume : Measure (Space d)).comap Subtype.val, f x.val = w x) ∧
      ∀ x y, |w x - w y| ≤ A * ‖x.val-y.val‖ ^ gamma := by
  have hmeas : MeasurableSet (Ioc a b ×ˢ Metric.ball x₀ R) :=
    measurableSet_Ioc.prod measurableSet_ball
  have hamb : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioc a b ×ˢ Metric.ball x₀ R),
      ∀ hz : z ∈ Ioc a b ×ˢ Metric.ball x₀ R, f z.2 = v ⟨z,hz⟩ := by
    apply (ae_restrict_iff_subtype hmeas).mpr
    filter_upwards [hae] with z hz
    intro hmem
    exact hz
  have hslices := ae_slices_of_ae_spacetime_restrict hamb
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b),
      t ∈ Ioc a b ∧ ∀ᵐ x ∂(volume : Measure (Space d)).restrict (Metric.ball x₀ R),
        ∀ hz : (t,x) ∈ Ioc a b ×ˢ Metric.ball x₀ R, f x = v ⟨(t,x),hz⟩ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hslices] with t ht hs
    exact ⟨ht, hs⟩
  have hnonzero : (volume : Measure ℝ).restrict (Ioc a b) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [Real.volume_Ioc, ENNReal.ofReal_eq_zero] using
      (not_le_of_gt (sub_pos.mpr hab))
  let : NeZero ((volume : Measure ℝ).restrict (Ioc a b)) := ⟨hnonzero⟩
  obtain ⟨t, ht, hslice⟩ := Filter.Eventually.exists hgood
  let w : {x : Space d // x ∈ Metric.ball x₀ R} → ℝ :=
    fun x => v ⟨(t,x.val),ht,x.property⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · exact hv.comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk
      (fun x => ⟨ht,x.property⟩))
  · have hwambient : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (Metric.ball x₀ R),
        ∀ hx : x ∈ Metric.ball x₀ R, f x = w ⟨x,hx⟩ := by
      filter_upwards [hslice] with x hx
      intro hmem
      exact hx ⟨ht,hmem⟩
    have hwsub := (ae_restrict_iff_subtype measurableSet_ball).mp hwambient
    filter_upwards [hwsub] with x hx
    exact hx x.property
  · intro x y
    exact hbound t ht x.val x.property y.val y.property

end MathLeanDirichletHeatKernelBounds.Internal
