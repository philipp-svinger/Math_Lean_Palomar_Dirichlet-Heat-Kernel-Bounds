/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.Tactic.Ring

/-! Real product-space L² bounds from finite mixed source norms. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- A finite mixed norm on finite-volume factors controls the real product L²
norm of the original almost-everywhere strongly measurable source. -/
theorem eLpNorm_two_toReal_le_finite_mixedLpNorm
    (q r : ℝ≥0∞) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (I : Set ℝ) (hI : volume I < ∞) (D : Set (Space d)) (hD : volume D < ∞)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hfin : mixedLpNorm q r I D f < ∞) :
    MemLp f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) ∧
      (eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal ≤
        (volume I).toReal ^ ((1 / 2 : ℝ) - invExponent q) *
          (volume D).toReal ^ ((1 / 2 : ℝ) - invExponent r) *
            (mixedLpNorm q r I D f).toReal := by
  have hmem := memLp_two_of_finite_mixedLpNorm q r hq hr I hI D hD f hf hfin
  have hbound := mixedLpNorm_two_two_le_finite_mixed q r hq hr I hI D hD f hf
  let fm := hf.mk f
  have hfm : Measurable fm := hf.measurable_mk
  have hrep : f =ᵐ[((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))] fm :=
    hf.ae_eq_mk
  have hprodEq : mixedLpNorm 2 2 I D f =
      eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    calc
      mixedLpNorm 2 2 I D f = mixedLpNorm 2 2 I D fm :=
        mixedLpNorm_congr_ae 2 2 I D hrep
      _ = eLpNorm fm 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
        mixedLpNorm_two_two_eq_prod I D fm hfm
      _ = eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
        eLpNorm_congr_ae hrep.symm
  have htime := mixedL2_time_factor_lt_top q hq I hI
  have hspace := mixedL2_space_factor_lt_top r hr D hD
  have hRHSfinite :
      volume I ^ (((2 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal) *
        volume D ^ (((2 : ℝ≥0∞)⁻¹).toReal - (r⁻¹).toReal) *
          mixedLpNorm q r I D f < ∞ := by
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top htime hspace) hfin
  have hbound' : eLpNorm f 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) ≤
        volume I ^ (((2 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal) *
          volume D ^ (((2 : ℝ≥0∞)⁻¹).toReal - (r⁻¹).toReal) *
            mixedLpNorm q r I D f := by
    rw [← hprodEq]
    exact hbound
  have hreal := ENNReal.toReal_mono hRHSfinite.ne hbound'
  have hreal' :
      (eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal ≤
        (volume I).toReal ^ (((2 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal) *
          (volume D).toReal ^ (((2 : ℝ≥0∞)⁻¹).toReal - (r⁻¹).toReal) *
            (mixedLpNorm q r I D f).toReal := by
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using hreal
  refine ⟨hmem, ?_⟩
  simpa [invExponent, ENNReal.toReal_inv] using hreal'

/-- The (L^p_tL^\infty_x) specialization, squared, with the exact finite
time-volume factor used in zero-data source energy estimates. -/
theorem eLpNorm_two_toReal_sq_le_finite_mixedLpNorm_top
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hI : volume I < ∞) (D : Set (Space d)) (hD : volume D < ∞)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hfin : mixedLpNorm p ⊤ I D f < ∞) :
    MemLp f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) ∧
      (eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal ^ 2 ≤
        (volume I).toReal ^ (1 - 2 * invExponent p) *
          (volume D).toReal * (mixedLpNorm p ⊤ I D f).toReal ^ 2 := by
  obtain ⟨hmem, hbound⟩ :=
    eLpNorm_two_toReal_le_finite_mixedLpNorm p ⊤ hp le_top I hI D hD f hf hfin
  have hbound' :
      (eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal ≤
        (volume I).toReal ^ ((1 / 2 : ℝ) - invExponent p) *
          (volume D).toReal ^ (1 / 2 : ℝ) * (mixedLpNorm p ⊤ I D f).toReal := by
    simpa only [invExponent_top, sub_zero] using hbound
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hbound' 2
  have htimeSq :
      ((volume I).toReal ^ ((1 / 2 : ℝ) - invExponent p)) ^ 2 =
        (volume I).toReal ^ (1 - 2 * invExponent p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    congr 1
    ring
  have hspaceSq :
      ((volume D).toReal ^ (1 / 2 : ℝ)) ^ 2 = (volume D).toReal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  refine ⟨hmem, ?_⟩
  calc
    (eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal ^ 2 ≤
        ((volume I).toReal ^ ((1 / 2 : ℝ) - invExponent p) *
          (volume D).toReal ^ (1 / 2 : ℝ) * (mixedLpNorm p ⊤ I D f).toReal) ^ 2 := hsq
    _ = (volume I).toReal ^ (1 - 2 * invExponent p) *
          (volume D).toReal * (mixedLpNorm p ⊤ I D f).toReal ^ 2 := by
      rw [mul_pow, mul_pow, htimeSq, hspaceSq]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
