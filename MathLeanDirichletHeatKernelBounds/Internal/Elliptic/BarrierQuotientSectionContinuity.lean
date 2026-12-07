/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientSectionBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SectionIntegralContinuity

/-! Continuity of the weighted quotient sections through the terminal time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- The inverse barrier is locally integrable at every positive-depth
point and through the curved boundary under the inverse-distance moment. -/
theorem integrableOn_inv_barrier_of_distance_moment
    {d : ℕ} {s b : ℝ} (hb : 0 < b) (Ω D : Set (Space d))
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) (hD : MeasurableSet D) (hSub : D ⊆ Ω)
    (ψ : Space d → ℝ) (hψ : Continuous ψ)
    (hBound : ∀ x ∈ D, b * boundaryDistance Ω x ^ s ≤ ψ x)
    (hMoment : IntegrableOn (fun x => boundaryDistance Ω x ^ (-s)) D volume) :
    IntegrableOn (fun x => (ψ x)⁻¹) D volume := by
  have hInt := hMoment.const_mul b⁻¹
  apply hInt.mono' (hψ.measurable.inv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hD] with x hx
  have hPos := boundaryDistance_pos hΩ hΩc (hSub hx)
  have hp : 0 < b * boundaryDistance Ω x ^ s := mul_pos hb (Real.rpow_pos_of_pos hPos s)
  have hΨ := hp.trans_le (hBound x hx)
  change ‖(ψ x)⁻¹‖ ≤ b⁻¹ * boundaryDistance Ω x ^ (-s)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hΨ.le), Real.rpow_neg hPos.le, ← mul_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hp (hBound x hx)

/-- A continuous numerator and integrable inverse barrier control the
quotient integral on every time section of the closed cylinder. -/
theorem continuousOn_spatial_quotient_section_abs_integral
    {d : ℕ} {a b : ℝ} (D : Set (Space d))
    (hD : MeasurableSet D) (hDb : IsCompact (closure D))
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (c : ℝ)
    (hu : ContinuousOn u (Icc a b ×ˢ closure D))
    (hψ : Continuous ψ) (hPos : ∀ x ∈ D, 0 < ψ x)
    (hInv : IntegrableOn (fun x => (ψ x)⁻¹) D volume) :
    ContinuousOn (fun t => ∫ x in D, |u (t, x) / ψ x - c|) (Icc a b) := by
  let f (t : ℝ) (x : Space d) := |u (t, x) / ψ x - c|
  have hS : IsCompact (Icc a b ×ˢ closure D) := isCompact_Icc.prod hDb
  obtain ⟨M, hM⟩ := hS.bddAbove_image hu.abs
  let μ := (volume : Measure (Space d)).restrict D
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hDb.measure_lt_top).ne
  intro t₀ ht₀
  let l := 𝓝[Icc a b] t₀
  have hTime : ∀ᶠ t in l, t ∈ Icc a b := eventually_mem_nhdsWithin
  change Tendsto (fun t => ∫ x, f t x ∂μ) l (𝓝 (∫ x, f t₀ x ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence (fun x => M * (ψ x)⁻¹ + |c|)
  · filter_upwards [hTime] with t ht
    have hc : ContinuousOn (fun x => u (t, x)) D :=
      hu.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨ht, subset_closure hx⟩)
    have hf : ContinuousOn (f t) D :=
      ((hc.div hψ.continuousOn (fun x hx => (hPos x hx).ne')).sub continuousOn_const).abs
    exact hf.aestronglyMeasurable hD
  · filter_upwards [hTime] with t ht
    filter_upwards [ae_restrict_mem hD] with x hx
    have hBound : |u (t, x)| ≤ M := hM (mem_image_of_mem _ ⟨ht, subset_closure hx⟩)
    change ‖f t x‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t x from abs_nonneg _)]
    change |u (t, x) / ψ x - c| ≤ _
    refine (abs_sub _ _).trans (add_le_add_left ?_ |c|)
    rw [abs_div, abs_of_pos (hPos x hx), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hBound (inv_nonneg.mpr (hPos x hx).le)
  · exact (hInv.const_mul M).add (integrable_const _)
  · filter_upwards [ae_restrict_mem hD] with x hx
    have hc : ContinuousOn (fun t => u (t, x)) (Icc a b) :=
      hu.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨ht, subset_closure hx⟩)
    exact ((hc.div_const _).sub continuousOn_const).abs t₀ ht₀

/-- Transfer the measured quotient section inequality to every section of
the same continuous representative using the integrable inverse barrier. -/
theorem spatial_quotient_section_abs_integral_le_closed_of_ae
    {d : ℕ} {a b : ℝ} (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hDb : IsCompact (closure D))
    (u v : SpaceTime d → ℝ) (ψ : Space d → ℝ) (c M : ℝ)
    (hv : ContinuousOn v (Icc a b ×ˢ closure D))
    (hψ : Continuous ψ) (hPos : ∀ x ∈ D, 0 < ψ x)
    (hInv : IntegrableOn (fun x => (ψ x)⁻¹) D volume)
    (he : u =ᵐ[volume.restrict (Ioo a b ×ˢ D)] v)
    (hBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      (∫ x in D, |u (t, x) / ψ x - c|) ≤ M) :
    ∀ t ∈ Icc a b, (∫ x in D, |v (t, x) / ψ x - c|) ≤ M := by
  let F (t : ℝ) := ∫ x in D, |v (t, x) / ψ x - c|
  have hF : ContinuousOn F (Icc a b) :=
    continuousOn_spatial_quotient_section_abs_integral D hD hDb v ψ c hv hψ hPos hInv
  have hA : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), F t ≤ M := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict he, hBound] with t ht hb
    have h := integral_congr_ae (ht.mono fun x hx => congrArg (fun q => |q / ψ x - c|) hx)
    change (∫ x in D, |u (t, x) / ψ x - c|) = F t at h
    rwa [h] at hb
  have hClosed : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc a b), F t ≤ M := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact hA
  have hEq : (fun t => min (F t) M) =ᵐ[(volume : Measure ℝ).restrict (Icc a b)] F :=
    hClosed.mono fun _ ht => min_eq_left ht
  have hset : Icc a b ⊆ closure (interior (Icc a b)) := by rw [interior_Icc, closure_Ioo hab.ne]
  have h := Measure.eqOn_of_ae_eq hEq (hF.inf continuousOn_const) hF hset
  exact fun t ht => min_eq_left_iff.mp (h ht)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
