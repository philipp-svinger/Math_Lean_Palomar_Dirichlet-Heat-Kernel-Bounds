/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.AffineDomainL2Trace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Affine transport of canonical L² traces to a physical cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory
open scoped ENNReal

/-- Restrict a physical canonical L² trace to a cap and pull it back through
an affine parabolic chart. The resulting path is continuous wherever the
physical path is continuous, and its sections represent the actual pulled
back solution almost everywhere in time. -/
theorem affine_cap_l2_trace_exists
    {d : ℕ} (Ω E : Set (Space d)) (hEΩ : E ⊆ Ω) (hE : MeasurableSet E)
    (I J : Set ℝ) (hI : MeasurableSet I)
    (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (H : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict Ω))
    (hH : ContinuousOn H J) (u : SpaceTime d → ℝ)
    (hsections : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (H t : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Ω]
        (fun x => u (t, x))) :
    ∃ Hcap : ℝ → Lp ℝ 2
        ((volume : Measure (Space d)).restrict
          (spatialAffine x₀ R hR O ⁻¹' E)),
      ContinuousOn Hcap (timeAffine t₀ R s hR ⁻¹' J) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict
          (timeAffine t₀ R s hR ⁻¹' I),
        (Hcap t : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict
          (spatialAffine x₀ R hR O ⁻¹' E)]
          (fun x => u (spacetimeAffine t₀ x₀ R s hR O (t, x))) := by
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let μΩ : Measure (Space d) := (volume : Measure (Space d)).restrict Ω
  let μE : Measure (Space d) := (volume : Measure (Space d)).restrict E
  have hμ : μE ≤ (1 : ℝ≥0∞) • μΩ := by
    rw [one_smul]
    exact Measure.restrict_mono_set _ hEΩ
  let restrictMap : Lp ℝ 2 μΩ →L[ℝ] Lp ℝ 2 μE :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ
  let pullbackMap : Lp ℝ 2 μE →L[ℝ]
      Lp ℝ 2 ((volume : Measure (Space d)).restrict (S ⁻¹' E)) :=
    spatialAffine_l2_pullback E hE x₀ R hR O
  let A : Lp ℝ 2 μΩ →L[ℝ]
      Lp ℝ 2 ((volume : Measure (Space d)).restrict (S ⁻¹' E)) :=
    pullbackMap.comp restrictMap
  let Hcap : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict (S ⁻¹' E)) :=
    fun t => A (H (T t))
  have hQT : QuasiMeasurePreserving T
      ((volume : Measure ℝ).restrict (T ⁻¹' I))
      ((volume : Measure ℝ).restrict I) := by
    refine ⟨T.continuous.measurable.aemeasurable, ?_⟩
    change Measure.map (timeAffine t₀ R s hR)
      ((volume : Measure ℝ).restrict (timeAffine t₀ R s hR ⁻¹' I)) ≪
        (volume : Measure ℝ).restrict I
    rw [timeAffine_map_restrict t₀ R s hR I hI]
    exact Measure.smul_absolutelyContinuous
  have hQS : QuasiMeasurePreserving S
      ((volume : Measure (Space d)).restrict (S ⁻¹' E)) μE := by
    refine ⟨S.continuous.measurable.aemeasurable, ?_⟩
    change Measure.map (spatialAffine x₀ R hR O)
      ((volume : Measure (Space d)).restrict
        (spatialAffine x₀ R hR O ⁻¹' E)) ≪ μE
    rw [spatialAffine_map_restrict x₀ R hR O E hE]
    exact Measure.smul_absolutelyContinuous
  have hHT : ContinuousOn (fun t => H (T t)) (T ⁻¹' J) := by
    exact hH.comp
      (T.continuous.continuousOn.mono (Set.subset_univ _))
      (by intro t ht; exact ht)
  have hHcap : ContinuousOn Hcap (T ⁻¹' J) := by
    dsimp [Hcap]
    exact A.continuous.continuousOn.comp hHT (by
      intro t ht
      exact Set.mem_univ _)
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ).restrict (T ⁻¹' I),
      (H (T t) : Space d → ℝ) =ᵐ[μΩ] (fun x => u (T t, x)) :=
    hQT.ae hsections
  refine ⟨Hcap, hHcap, ?_⟩
  filter_upwards [hgood] with t ht
  have hsectionCap :
      (H (T t) : Space d → ℝ) =ᵐ[μE] (fun x => u (T t, x)) :=
    ae_restrict_of_ae_restrict_of_subset hEΩ ht
  have hsectionComp :
      (restrictMap (H (T t)) : Space d → ℝ) =ᵐ[μE]
        (fun x => u (T t, x)) :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ (H (T t))).trans hsectionCap
  have hpull :
      (Hcap t : Space d → ℝ) =ᵐ[
        (volume : Measure (Space d)).restrict (S ⁻¹' E)]
        (fun x => u (T t, S x)) := by
    change (spatialAffine_l2_pullback E hE x₀ R hR O
      (restrictMap (H (T t))) : Space d → ℝ) =ᵐ[
        (volume : Measure (Space d)).restrict (S ⁻¹' E)] _
    exact (spatialAffine_l2_pullback_ae E hE x₀ R hR O
      (restrictMap (H (T t)))).trans (hQS.ae_eq_comp hsectionComp)
  exact hpull

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
