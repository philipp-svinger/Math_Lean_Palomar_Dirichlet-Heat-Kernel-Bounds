/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! A measurable time envelope for an actual finite mixed source. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open scoped ENNReal NNReal

/-- A finite actual `Lᵖ_t L∞_x` source has a measurable real envelope given
almost everywhere by the essential supremum of its actual spatial slices. -/
theorem mixedLpNorm_source_envelope {d : ℕ} {a b : ℝ} (hab : a < b)
    (p : ℝ≥0∞) (hp : 2 ≤ p) (D : Set (Space d)) (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (hfNorm : mixedLpNorm p ∞ (Ioo a b) D f < ∞) :
    ∃ g : ℝ → ℝ,
      Measurable g ∧
      (∀ t, 0 ≤ g t) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
        g t = (eLpNorm (fun x => f (t, x)) ∞ (volume.restrict D)).toReal) ∧
      MemLp g 2 ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D),
        |f z| ≤ g z.1) ∧
      (∫ t, g t ∂(volume : Measure ℝ).restrict (Ioo a b)) ≤
        (b - a) ^ (1 - invExponent p) * (mixedLpNorm p ∞ (Ioo a b) D f).toReal := by
  let I : Set ℝ := Ioo a b
  let μ : Measure ℝ := (volume : Measure ℝ).restrict I
  let ν : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let fm : SpaceTime d → ℝ := hf.mk f
  let F : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x => fm (t, x)) ∞ ν
  let g : ℝ → ℝ := fun t => (F t).toReal
  have hfm : Measurable fm := hf.measurable_mk
  have hsource : mixedLpNorm p ∞ I D fm = mixedLpNorm p ∞ I D f :=
    mixedLpNorm_congr_ae p ∞ I D hf.ae_eq_mk.symm
  have hFnorm : eLpNorm F p μ < ∞ := by
    change mixedLpNorm p ∞ I D fm < ∞
    rw [hsource]
    simpa [I] using hfNorm
  have hFmeas : Measurable F := measurable_spatial_eLpNorm ∞ D fm hfm
  have hgmeas : Measurable g := hFmeas.ennreal_toReal
  have hgStrong : AEStronglyMeasurable g μ := hgmeas.aestronglyMeasurable
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hgnorm : eLpNorm g p μ = mixedLpNorm p ∞ I D f := by
    change eLpNorm (fun t => (F t).toReal) p μ = _
    rw [eLpNorm_toReal_of_lt_top μ p hp0 F hFnorm]
    change mixedLpNorm p ∞ I D fm = _
    exact hsource
  have hgMemLpP : MemLp g p μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero hp0]
    rw [hgnorm]
    simpa [I] using hfNorm
  have hIlt : (volume : Measure ℝ) I < ∞ := by
    dsimp [I]
    exact measure_Ioo_lt_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hIlt.ne
  have hgMemLp2 : MemLp g 2 μ := hgMemLpP.mono_exponent hp
  have hsections : ∀ᵐ t ∂μ,
      (fun x => f (t, x)) =ᵐ[ν] (fun x => fm (t, x)) :=
    ae_slices_of_ae_spacetime_restrict (I := I) (D := D) hf.ae_eq_mk
  have hrep : ∀ᵐ t ∂μ,
      g t = (eLpNorm (fun x => f (t, x)) ∞ ν).toReal := by
    filter_upwards [hsections] with t ht
    have hnorm := eLpNorm_congr_ae (p := ∞) ht
    change (F t).toReal = _
    exact congrArg ENNReal.toReal hnorm.symm
  have hFfinite : ∀ᵐ t ∂μ, F t < ∞ :=
    ae_lt_top_of_ennreal_eLpNorm_lt_top μ p hp0 F hFnorm
  have hsliceBound : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, |fm (t, x)| ≤ g t := by
    filter_upwards [hFfinite] with t ht
    have hmem : MemLp (fun x => fm (t, x)) ∞ ν :=
      (memLp_iff_eLpNorm_of_ne_zero (p := ∞) (by simp)).2 ht
    have hLpEq : lpNorm (fun x => fm (t, x)) ∞ ν = g t := by rfl
    filter_upwards [ae_le_lpNorm_exponent_top hmem] with x hx
    simpa only [Real.norm_eq_abs, hLpEq] using hx
  have hprodBound : ∀ᵐ z ∂μ.prod ν, |fm z| ≤ g z.1 := by
    have hmeas : MeasurableSet {z : SpaceTime d | |fm z| ≤ g z.1} := by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using
        measurableSet_le hfm.norm (hgmeas.comp measurable_fst)
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    exact hsliceBound
  have hmodelBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D),
      |fm z| ≤ g z.1 := by
    rw [spacetime_restrict_eq_prod I D]
    exact hprodBound
  have hactualBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D),
      |f z| ≤ g z.1 := by
    filter_upwards [hf.ae_eq_mk, hmodelBound] with z hz hb
    simpa only [hz] using hb
  have hlength : 0 < b - a := sub_pos.mpr hab
  have hIvol : (volume : Measure ℝ) I = ENNReal.ofReal (b - a) := by
    simp [I, Real.volume_Ioo]
  have hInvForm : 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal =
      1 - invExponent p := by
    simp [invExponent, ENNReal.toReal_inv]
  have hinv : invExponent p ≤ 1 / 2 := by
    have hinvENN : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp
    have hinvReal := ENNReal.toReal_mono
      (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞) hinvENN
    simpa [invExponent, ENNReal.toReal_inv] using hinvReal
  have hexponent : 0 ≤ 1 - invExponent p := by linarith
  have hfactorFinite : (volume : Measure ℝ) I ^ (1 - invExponent p) < ∞ := by
    rw [hIvol, ENNReal.ofReal_rpow_of_nonneg hlength.le hexponent]
    exact ENNReal.ofReal_lt_top
  have hfactorToReal :
      ((volume : Measure ℝ) I ^ (1 - invExponent p)).toReal =
        (b - a) ^ (1 - invExponent p) := by
    rw [hIvol, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hlength.le]
  have hIlt' : (volume : Measure ℝ) I < ∞ := hIlt
  have htimeEmbedding := mixedLpNorm_time_embedding 1 p ∞
    (by norm_num) (le_trans (by norm_num) hp) I hIlt' D fm hfm
  have htimeEmbeddingF : eLpNorm F 1 μ ≤
      mixedLpNorm p ∞ I D fm * (volume : Measure ℝ) I ^ (1 - invExponent p) := by
    simpa only [mixedLpNorm, F, μ, hInvForm] using htimeEmbedding
  have hmodelNormFinite : mixedLpNorm p ∞ I D fm < ∞ := by
    rw [hsource]
    simpa [I] using hfNorm
  have htimeRhsFinite :
      mixedLpNorm p ∞ I D fm * (volume : Measure ℝ) I ^ (1 - invExponent p) < ∞ :=
    ENNReal.mul_lt_top hmodelNormFinite hfactorFinite
  have hFone : eLpNorm F 1 μ < ∞ := htimeEmbeddingF.trans_lt htimeRhsFinite
  have htoRealOne := eLpNorm_toReal_of_lt_top μ 1 one_ne_zero F hFone
  have htimeBound : eLpNorm g 1 μ ≤
      mixedLpNorm p ∞ I D f * (volume : Measure ℝ) I ^ (1 - invExponent p) := by
    calc
      eLpNorm g 1 μ = eLpNorm F 1 μ := htoRealOne
      _ ≤ mixedLpNorm p ∞ I D fm * (volume : Measure ℝ) I ^ (1 - invExponent p) :=
        htimeEmbeddingF
      _ = mixedLpNorm p ∞ I D f * (volume : Measure ℝ) I ^ (1 - invExponent p) := by
        rw [hsource]
  have htimeBoundReal := ENNReal.toReal_mono
    (ENNReal.mul_lt_top hfNorm hfactorFinite).ne htimeBound
  have hnonneg (t : ℝ) : 0 ≤ g t := ENNReal.toReal_nonneg
  have hIntegralEq :
      (∫ t, g t ∂μ) = (eLpNorm g 1 μ).toReal := by
    calc
      (∫ t, g t ∂μ) = ∫ t, ‖g t‖ ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => (show ‖g t‖ = g t from by
          rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t)]).symm
      _ = lpNorm g 1 μ := (lpNorm_one_eq_integral_norm hgStrong).symm
      _ = (eLpNorm g 1 μ).toReal := rfl
  refine ⟨g, hgmeas, hnonneg, hrep, hgMemLp2, hactualBound, ?_⟩
  calc
    (∫ t, g t ∂μ) = (eLpNorm g 1 μ).toReal := hIntegralEq
    _ ≤ (mixedLpNorm p ∞ I D f * (volume : Measure ℝ) I ^
        (1 - invExponent p)).toReal := htimeBoundReal
    _ = (b - a) ^ (1 - invExponent p) *
        (mixedLpNorm p ∞ I D f).toReal := by
      rw [ENNReal.toReal_mul, hfactorToReal]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
