/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Restriction of actual domain L² traces, including the region where a spatial
cutoff equals one. All representative comparisons are almost everywhere. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {D E : Set (Space d)}

/-- The actual L² class obtained by restricting to a smaller spatial domain. -/
def domainL2Restrict (hDE : D ⊆ E) (v : Lp ℝ 2 (volume.restrict E)) :
    Lp ℝ 2 (volume.restrict D) :=
  ((Lp.memLp v).mono_measure (Measure.restrict_mono hDE le_rfl)).toLp v

theorem domainL2Restrict_ae (hDE : D ⊆ E) (v : Lp ℝ 2 (volume.restrict E)) :
    (domainL2Restrict hDE v : Space d → ℝ) =ᵐ[volume.restrict D] v :=
  MemLp.coeFn_toLp _

theorem domainL2Restrict_norm_le (hDE : D ⊆ E)
    (v : Lp ℝ 2 (volume.restrict E)) : ‖domainL2Restrict hDE v‖ ≤ ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (domainL2Restrict_ae hDE v)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
    (eLpNorm_mono_measure _ (Measure.restrict_mono hDE le_rfl))

/-- Spatial restriction is a bounded linear map with contraction constant one. -/
def domainL2RestrictCLM (hDE : D ⊆ E) :
    Lp ℝ 2 (volume.restrict E) →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  let L : Lp ℝ 2 (volume.restrict E) →ₗ[ℝ] Lp ℝ 2 (volume.restrict D) :=
    { toFun := domainL2Restrict hDE
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [domainL2Restrict_ae hDE (v + w),
          domainL2Restrict_ae hDE v, domainL2Restrict_ae hDE w,
          (Lp.coeFn_add v w).filter_mono (ae_mono (Measure.restrict_mono hDE le_rfl)),
          Lp.coeFn_add (domainL2Restrict hDE v) (domainL2Restrict hDE w)]
          with x hvw hv hw hadd hsum
        simp only [Pi.add_apply] at hadd hsum
        rw [hvw, hadd, hsum, hv, hw]
      map_smul' := by
        intro c v
        change domainL2Restrict hDE (c • v) = c • domainL2Restrict hDE v
        apply Lp.ext
        filter_upwards [domainL2Restrict_ae hDE (c • v),
          domainL2Restrict_ae hDE v,
          (Lp.coeFn_smul c v).filter_mono (ae_mono (Measure.restrict_mono hDE le_rfl)),
          Lp.coeFn_smul c (domainL2Restrict hDE v)] with x hcv hv hsmul hsum
        simp only [Pi.smul_apply] at hsmul hsum
        rw [hcv, hsmul, hsum, hv] }
  L.mkContinuous 1 (by
    intro v
    change ‖domainL2Restrict hDE v‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using domainL2Restrict_norm_le hDE v)

theorem domainL2RestrictCLM_ae (hDE : D ⊆ E)
    (v : Lp ℝ 2 (volume.restrict E)) :
    (domainL2RestrictCLM hDE v : Space d → ℝ) =ᵐ[volume.restrict D] v :=
  domainL2Restrict_ae hDE v

/-- A continuous trace of `ηu` restricts to a continuous trace of `u` on any
smaller domain where the actual multiplier is one. No all-time assertion is
made about an arbitrary original spacetime representative. -/
theorem continuousTrace_restrict_of_multiplier_one
    (hD : MeasurableSet D) (hDE : D ⊆ E) (I J : Set ℝ)
    (η : Space d → ℝ) (hη : ∀ x ∈ D, η x = 1)
    (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict E))
    (hc : ContinuousOn h J)
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => η x * u (t, x))) :
    ContinuousOn (fun t => domainL2RestrictCLM hDE (h t)) J ∧
      (∀ᵐ t ∂volume.restrict I,
        (domainL2RestrictCLM hDE (h t) : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => u (t, x))) := by
  refine ⟨(domainL2RestrictCLM hDE).continuous.comp_continuousOn hc, ?_⟩
  filter_upwards [hrep] with t ht
  have htD := ht.filter_mono (ae_mono (Measure.restrict_mono hDE le_rfl))
  filter_upwards [domainL2RestrictCLM_ae hDE (h t), htD, ae_restrict_mem hD]
    with x hx htx hxD
  rw [hx, htx, hη x hxD, one_mul]

/-- The actual ball cutoff trace gives the original function's trace on the
half-radius boundary domain. This is the final spatial restriction step after
constructing the localized trace. -/
theorem ballCutoff_trace_restrict
    (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (I J : Set ℝ)
    (u : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict (Ω ∩ Metric.ball x₀ R)))
    (hc : ContinuousOn h J)
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict (Ω ∩ Metric.ball x₀ R)]
        (fun x => ballCutoff x₀ R hR x * u (t, x))) :
    ∃ hsmall : ℝ → Lp ℝ 2 (volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))),
      ContinuousOn hsmall J ∧
      (∀ᵐ t ∂volume.restrict I,
        (hsmall t : Space d → ℝ) =ᵐ[volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))]
          (fun x => u (t, x))) ∧
      (∀ t, ‖hsmall t‖ ≤ ‖h t‖) := by
  have hsub : Ω ∩ Metric.ball x₀ (R / 2) ⊆ Ω ∩ Metric.ball x₀ R :=
    inter_subset_inter_right Ω (Metric.ball_subset_ball (by linarith))
  have htrace := continuousTrace_restrict_of_multiplier_one
    (hΩ.inter measurableSet_ball) hsub I J (ballCutoff x₀ R hR)
    (fun x hx => ballCutoff_one x₀ R hR (Metric.ball_subset_closedBall hx.2))
    u h hc hrep
  exact ⟨fun t => domainL2RestrictCLM hsub (h t), htrace.1, htrace.2,
    fun t => domainL2Restrict_norm_le hsub (h t)⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
