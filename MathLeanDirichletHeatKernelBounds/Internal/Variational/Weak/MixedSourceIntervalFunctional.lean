/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTimeExtension
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceEnergyFunctional

/-! Transport of the strict mixed-source energy functionals to measurable
time subsets of their enclosing cylinders. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Integrals against a time-zero-extended test reduce to the original time
set. Only the time indicator must be measurable; the spatial set may be an
arbitrary subset of the enclosing ball. -/
theorem integral_timeZeroExtend_pair {d : ℕ} {I J : Set ℝ}
    (hI : MeasurableSet I) (hIJ : I ⊆ J) (D : Set (Space d))
    (f w F : SpaceTime d → ℝ)
    (hF : Integrable
      (fun z => F z * ((I ×ˢ (univ : Set (Space d))).indicator w z))
      (volume.restrict (J ×ˢ D)))
    (hAE : (fun z => F z * ((I ×ˢ (univ : Set (Space d))).indicator w z)) =ᵐ[volume.restrict
      (J ×ˢ D)]
        (I ×ˢ (univ : Set (Space d))).indicator (fun z => f z * w z)) :
    Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
      (∫ z in J ×ˢ D,
        F z * ((I ×ˢ (univ : Set (Space d))).indicator w z)) =
        ∫ z in I ×ˢ D, f z * w z := by
  let S : Set (SpaceTime d) := I ×ˢ (univ : Set (Space d))
  let μ : Measure (SpaceTime d) := volume.restrict (J ×ˢ D)
  have hS : MeasurableSet S := hI.prod MeasurableSet.univ
  have hrestrict : μ.restrict S = volume.restrict (I ×ˢ D) := by
    dsimp [μ, S]
    rw [Measure.restrict_restrict hS, prod_inter_prod]
    simp [Set.inter_eq_left.mpr hIJ]
  have hInd : Integrable (S.indicator (fun z => f z * w z)) μ :=
    hF.congr hAE
  have hInt : Integrable (fun z => f z * w z) (μ.restrict S) :=
    (integrable_indicator_iff hS).mp hInd
  refine ⟨by simpa only [hrestrict] using hInt, ?_⟩
  calc
    (∫ z in J ×ˢ D,
      F z * ((I ×ˢ (univ : Set (Space d))).indicator w z)) =
        ∫ z, F z * S.indicator w z ∂μ := rfl
    _ = ∫ z, S.indicator (fun z => f z * w z) z ∂μ :=
      integral_congr_ae hAE
    _ = ∫ z in S, f z * w z ∂μ := integral_indicator hS
    _ = ∫ z in I ×ˢ D, f z * w z := by rw [hrestrict]

/-- A strict mixed source yields the same energy-dual approximation estimate
on every measurable time subset of its enclosing cylinder. Functionals are
pulled back through literal zero extension, while their pairings are computed
on the requested time set. -/
theorem mixedSource_interval_energyFunctional_approximation {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R → ∀ (I : Set ℝ),
      MeasurableSet I → I ⊆ Ioo (t₀ - R ^ (2 * s)) t₀ →
      ∀ f : SpaceTime d → ℝ,
      (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D))) →
      (hN : mixedLpNorm q r I D f < ∞) →
      ∃ (F : ParabolicEnergy d s D I →L[ℝ] ℝ)
        (Fₙ : ℕ → ParabolicEnergy d s D I →L[ℝ] ℝ),
        ‖F‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r I D f).toReal ∧
        (∀ n, ‖Fₙ n‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r I D f).toReal) ∧
        (∀ (u : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents u w →
          Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
          F u = ∫ z in I ×ˢ D, f z * w z) ∧
        (∀ n (u : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents u w →
          Integrable (fun z => boundedSourceApprox (hf.mk f) n z * w z)
            (volume.restrict (I ×ˢ D)) ∧
          Fₙ n u = ∫ z in I ×ˢ D, boundedSourceApprox (hf.mk f) n z * w z) ∧
        Tendsto Fₙ atTop (𝓝 F) := by
  obtain ⟨C, hC, hCyl⟩ := mixedSource_energyFunctional_approximation
    hs hd q r hq hr hgap
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hDB I hI hIJ f hf hN
  let J : Set ℝ := Ioo (t₀ - R ^ (2 * s)) t₀
  have hIJ' : I ⊆ J := hIJ
  let S : Set (SpaceTime d) := I ×ˢ (univ : Set (Space d))
  let g : SpaceTime d → ℝ := S.indicator f
  have hg : AEStronglyMeasurable g (volume.restrict (J ×ˢ D)) := by
    dsimp [g, S, J]
    exact aestronglyMeasurable_time_zeroExtend hI hIJ' D f hf
  have hnorm : mixedLpNorm q r J D g = mixedLpNorm q r I D f := by
    dsimp [g, S, J]
    exact mixedLpNorm_time_zeroExtend q r hI hIJ' D f
  have hN' : mixedLpNorm q r J D g < ∞ := by rw [hnorm]; exact hN
  obtain ⟨FJ, FJₙ, hFJ, hFJₙ, hpairJ, hpairJₙ, hlimJ⟩ :=
    hCyl R hR t₀ x₀ D hDB g hg hN'
  have hFJ' : ‖FJ‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
      (d : ℝ) * invExponent r - 2 * s * invExponent q) *
        (mixedLpNorm q r I D f).toReal := by
    rw [← hnorm]
    exact hFJ
  have hFJₙ' (n : ℕ) : ‖FJₙ n‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
      (d : ℝ) * invExponent r - 2 * s * invExponent q) *
        (mixedLpNorm q r I D f).toReal := by
    rw [← hnorm]
    exact hFJₙ n
  let L : ParabolicEnergy d s D I →L[ℝ] ParabolicEnergy d s D J :=
    EnergyIntersection.zeroExtendCLM (Q := parabolicEnergyInclusion d s D) hI hIJ'
  have hL : ‖L‖ ≤ 1 := by
    exact EnergyIntersection.zeroExtendCLM_norm_le_one
      (Q := parabolicEnergyInclusion d s D) (I := I) (J := J) hI hIJ'
  have hcompBound (A : ParabolicEnergy d s D J →L[ℝ] ℝ) :
      ‖A.comp L‖ ≤ ‖A‖ := by
    calc
      ‖A.comp L‖ ≤ ‖A‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
      _ = ‖A‖ := mul_one _
  refine ⟨FJ.comp L, fun n => (FJₙ n).comp L, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hcompBound FJ).trans hFJ'
  · intro n
    exact (hcompBound (FJₙ n)).trans (hFJₙ' n)
  · intro u w hw
    have hwJ : ParabolicEnergy.Represents (L u) (S.indicator w) := by
      change EnergyIntersection.Represents (parabolicEnergyInclusion d s D)
        (I := J) (EnergyIntersection.zeroExtend hI hIJ' u) (S.indicator w)
      exact EnergyIntersection.represents_zeroExtend
        (Q := parabolicEnergyInclusion d s D) (J := J) hw hI hIJ'
    obtain ⟨hIntJ, hvalJ⟩ := hpairJ (L u) (S.indicator w) hwJ
    have hAE : (fun z => g z * S.indicator w z) =ᵐ[
        volume.restrict (J ×ˢ D)]
          S.indicator (fun z => f z * w z) := by
      apply Filter.Eventually.of_forall
      intro z
      by_cases hz : z ∈ S <;> simp [g, S, Set.indicator, hz]
    obtain ⟨hIntI, hvalI⟩ :=
      integral_timeZeroExtend_pair hI hIJ' D f w g hIntJ hAE
    refine ⟨hIntI, ?_⟩
    calc
      (FJ.comp L) u = FJ (L u) := rfl
      _ = ∫ z in J ×ˢ D, g z * S.indicator w z := hvalJ
      _ = ∫ z in I ×ˢ D, f z * w z := hvalI
  · intro n u w hw
    have hwJ : ParabolicEnergy.Represents (L u) (S.indicator w) := by
      change EnergyIntersection.Represents (parabolicEnergyInclusion d s D)
        (I := J) (EnergyIntersection.zeroExtend hI hIJ' u) (S.indicator w)
      exact EnergyIntersection.represents_zeroExtend
        (Q := parabolicEnergyInclusion d s D) (J := J) hw hI hIJ'
    obtain ⟨hIntJ, hvalJ⟩ := hpairJₙ n (L u) (S.indicator w) hwJ
    let fₙ : SpaceTime d → ℝ := boundedSourceApprox (hf.mk f) n
    let gₙ : SpaceTime d → ℝ := boundedSourceApprox (hg.mk g) n
    have hrestrict : (volume.restrict (J ×ˢ D)).restrict S =
        volume.restrict (I ×ˢ D) := by
      dsimp [S]
      rw [Measure.restrict_restrict (hI.prod MeasurableSet.univ), prod_inter_prod]
      simp [Set.inter_eq_left.mpr hIJ']
    have hmemS : ∀ᵐ z ∂(volume.restrict (I ×ˢ D)), z ∈ S := by
      rw [← hrestrict]
      exact ae_restrict_mem (hI.prod MeasurableSet.univ)
    have hgRep : g =ᵐ[volume.restrict (I ×ˢ D)] hg.mk g := by
      rw [← hrestrict]
      exact (hg.ae_eq_mk).filter_mono (ae_mono Measure.restrict_le_self)
    have hsrcEq : hg.mk g =ᵐ[volume.restrict (I ×ˢ D)] hf.mk f := by
      filter_upwards [hgRep, hf.ae_eq_mk, hmemS] with z hgz hfz hz
      have hgf : g z = f z := by simp [g, S, hz]
      exact hgz.symm.trans (hgf.trans hfz)
    have hclip : gₙ =ᵐ[volume.restrict (I ×ˢ D)] fₙ := by
      filter_upwards [hsrcEq] with z hz
      simp only [gₙ, fₙ, boundedSourceApprox, hz]
    have hclipCond : ∀ᵐ z ∂(volume.restrict (J ×ˢ D)),
        z ∈ S → gₙ z = fₙ z :=
      (ae_restrict_iff' (μ := volume.restrict (J ×ˢ D))
        (hI.prod MeasurableSet.univ)).1 (by
          change ∀ᵐ z ∂(volume.restrict (J ×ˢ D)).restrict S, gₙ z = fₙ z
          rw [hrestrict]
          exact hclip)
    have hAE : (fun z => gₙ z * S.indicator w z) =ᵐ[
        volume.restrict (J ×ˢ D)] S.indicator (fun z => fₙ z * w z) := by
      filter_upwards [hclipCond] with z hclipz
      by_cases hz : z ∈ S
      · simp [Set.indicator, hz, hclipz hz]
      · simp [Set.indicator, hz]
    obtain ⟨hIntI, hvalI⟩ :=
      integral_timeZeroExtend_pair hI hIJ' D fₙ w gₙ hIntJ hAE
    refine ⟨hIntI, ?_⟩
    calc
      ((FJₙ n).comp L) u = FJₙ n (L u) := rfl
      _ = ∫ z in J ×ˢ D, gₙ z * S.indicator w z := hvalJ
      _ = ∫ z in I ×ˢ D, fₙ z * w z := hvalI
  · have hlimNorm : Tendsto (fun n => ‖FJₙ n - FJ‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero).mp hlimJ
    have hcompNorm : Tendsto
        (fun n => ‖(FJₙ n).comp L - FJ.comp L‖) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [sub_self, norm_zero] using hlimNorm)
        (fun n => norm_nonneg _)
        (fun n => ?_)
      have heq : (FJₙ n).comp L - FJ.comp L = (FJₙ n - FJ).comp L := by
        ext u
        simp
      rw [heq]
      calc
        ‖(FJₙ n - FJ).comp L‖ ≤ ‖FJₙ n - FJ‖ * ‖L‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖FJₙ n - FJ‖ * 1 :=
          mul_le_mul_of_nonneg_left hL (norm_nonneg _)
        _ = ‖FJₙ n - FJ‖ := mul_one _
    exact (tendsto_iff_norm_sub_tendsto_zero).mpr hcompNorm

end MathLeanDirichletHeatKernelBounds.Internal.Variational
