/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Actual limits of spatial integrals up to the terminal section. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- The integral of the absolute error over a fixed ball is continuous in
time for a function continuous on the corresponding compact cylinder. -/
theorem continuousOn_spatial_section_abs_integral
    {d : ℕ} {a b ρ : ℝ} (x₀ : Space d) (u : SpaceTime d → ℝ) (c : ℝ)
    (hu : ContinuousOn u (Icc a b ×ˢ closedBall x₀ ρ)) :
    ContinuousOn (fun t => ∫ x in ball x₀ ρ, |u (t, x) - c|) (Icc a b) := by
  let f (z : SpaceTime d) := |u z - c|
  let S := Icc a b ×ˢ closedBall x₀ ρ
  have hf : ContinuousOn f S := (hu.sub continuousOn_const).abs
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hS.bddAbove_image hf
  intro t₀ ht₀
  let μ := (volume : Measure (Space d)).restrict (ball x₀ ρ)
  let l := 𝓝[Icc a b] t₀
  have hTime : ∀ᶠ t in l, t ∈ Icc a b := eventually_mem_nhdsWithin
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  change Tendsto (fun t => ∫ x, f (t, x) ∂μ) l (𝓝 (∫ x, f (t₀, x) ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · filter_upwards [hTime] with t ht
    have hc : ContinuousOn (fun x => f (t, x)) (ball x₀ ρ) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨ht, ball_subset_closedBall hx⟩)
    exact hc.aestronglyMeasurable measurableSet_ball
  · filter_upwards [hTime] with t ht
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball x₀ ρ))] with x hx
    have hfx : f (t, x) ≤ M := hM (mem_image_of_mem _ ⟨ht, ball_subset_closedBall hx⟩)
    change ‖f (t, x)‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact hfx
  · exact integrable_const M
  · filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball x₀ ρ))] with x hx
    have hc : ContinuousOn (fun t => f (t, x)) (Icc a b) :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, ball_subset_closedBall hx⟩)
    exact hc t₀ ht₀

/-- The spatial section bound transfers from the original measured solution
to every section of its continuous representative on the closed cylinder. -/
theorem spatial_section_abs_integral_le_closed_of_ae
    {d : ℕ} {a b ρ : ℝ} (hab : a < b) (x₀ : Space d)
    (u v : SpaceTime d → ℝ) (c M : ℝ)
    (hv : ContinuousOn v (Icc a b ×ˢ closedBall x₀ ρ))
    (he : u =ᵐ[volume.restrict (Ioo a b ×ˢ ball x₀ ρ)] v)
    (hBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      (∫ x in ball x₀ ρ, |u (t, x) - c|) ≤ M) :
    ∀ t ∈ Icc a b, (∫ x in ball x₀ ρ, |v (t, x) - c|) ≤ M := by
  let F (t : ℝ) := ∫ x in ball x₀ ρ, |v (t, x) - c|
  have hF : ContinuousOn F (Icc a b) := continuousOn_spatial_section_abs_integral x₀ v c hv
  have hA : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), F t ≤ M := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict he, hBound] with t ht hb
    have h := integral_congr_ae (ht.mono fun _ hx => congrArg (fun r : ℝ => |r - c|) hx)
    change (∫ x in ball x₀ ρ, |u (t, x) - c|) = F t at h
    rwa [h] at hb
  have hClosed : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc a b), F t ≤ M := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact hA
  have hEq : (fun t => min (F t) M) =ᵐ[(volume : Measure ℝ).restrict (Icc a b)] F :=
    hClosed.mono fun _ ht => min_eq_left ht
  have hset : Icc a b ⊆ closure (interior (Icc a b)) := by
    rw [interior_Icc, closure_Ioo hab.ne]
  have h := Measure.eqOn_of_ae_eq hEq (hF.inf continuousOn_const) hF hset
  exact fun t ht => min_eq_left_iff.mp (h ht)

end MathLeanDirichletHeatKernelBounds.Internal
