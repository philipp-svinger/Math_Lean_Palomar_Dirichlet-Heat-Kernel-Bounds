/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Finite measure embeddings from finite mixed norms to product-space L². -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The finite-measure factor in the time embedding is finite, also when the
source exponent is infinite or the time set has measure zero. -/
theorem mixedL2_time_factor_lt_top (q : ℝ≥0∞) (hq : 2 ≤ q)
    (I : Set ℝ) (hI : volume I < ∞) :
    volume I ^ (((2 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal) < ∞ := by
  apply ENNReal.rpow_lt_top_of_nonneg ?_ (ne_of_lt hI)
  have hInv : q⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hq
  have hInvReal := ENNReal.toReal_mono (by simp) hInv
  exact sub_nonneg.mpr hInvReal

/-- The finite-measure factor in the spatial embedding is finite, also when
the source exponent is infinite or the spatial set has measure zero. -/
theorem mixedL2_space_factor_lt_top (r : ℝ≥0∞) (hr : 2 ≤ r)
    (D : Set (Space d)) (hD : volume D < ∞) :
    volume D ^ (((2 : ℝ≥0∞)⁻¹).toReal - (r⁻¹).toReal) < ∞ := by
  apply ENNReal.rpow_lt_top_of_nonneg ?_ (ne_of_lt hD)
  have hInv : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hr
  have hInvReal := ENNReal.toReal_mono (by simp) hInv
  exact sub_nonneg.mpr hInvReal

/-- A finite mixed norm with both exponents at least two controls the product
L² norm, with the sharp finite-volume factors. The source may be only almost
everywhere strongly measurable, and either exponent may be infinite. -/
theorem mixedLpNorm_two_two_le_finite_mixed
    (q r : ℝ≥0∞) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (I : Set ℝ) (hI : volume I < ∞) (D : Set (Space d)) (hD : volume D < ∞)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    mixedLpNorm 2 2 I D f ≤
      volume I ^ (((2 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal) *
        volume D ^ (((2 : ℝ≥0∞)⁻¹).toReal - (r⁻¹).toReal) *
          mixedLpNorm q r I D f := by
  let fm := hf.mk f
  have hfm : Measurable fm := hf.measurable_mk
  have hrep := hf.ae_eq_mk
  have hspace := mixedLpNorm_space_embedding q 2 r
    (le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) hq)
    (by norm_num) hr I D hD fm hfm
  have htime := mixedLpNorm_time_embedding 2 q 2
    (by norm_num) hq I hI D fm hfm
  have htimeExp :
      1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal =
        ((2 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal := by
    simp [ENNReal.toReal_inv]
  have hspaceExp :
      1 / (2 : ℝ≥0∞).toReal - 1 / r.toReal =
        ((2 : ℝ≥0∞)⁻¹).toReal - (r⁻¹).toReal := by
    simp [ENNReal.toReal_inv]
  have hmix : mixedLpNorm q r I D fm = mixedLpNorm q r I D f :=
    mixedLpNorm_congr_ae q r I D hrep.symm
  calc
    mixedLpNorm 2 2 I D f = mixedLpNorm 2 2 I D fm :=
      mixedLpNorm_congr_ae 2 2 I D hrep
    _ ≤ volume I ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal) *
          mixedLpNorm q 2 I D fm := by simpa only [mul_comm] using htime
    _ ≤ volume I ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal) *
          (volume D ^ (1 / (2 : ℝ≥0∞).toReal - 1 / r.toReal) *
            mixedLpNorm q r I D fm) := by
      gcongr
    _ = volume I ^ (((2 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal) *
          volume D ^ (((2 : ℝ≥0∞)⁻¹).toReal - (r⁻¹).toReal) *
            mixedLpNorm q r I D f := by
      rw [htimeExp, hspaceExp, hmix]
      ac_rfl

/-- Finite mixed norm on finite-volume factors gives actual product-space
`MemLp` for the original representative, including null factors. -/
theorem memLp_two_of_finite_mixedLpNorm
    (q r : ℝ≥0∞) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (I : Set ℝ) (hI : volume I < ∞) (D : Set (Space d)) (hD : volume D < ∞)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hfin : mixedLpNorm q r I D f < ∞) :
    MemLp f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
  let fm := hf.mk f
  have hfm : Measurable fm := hf.measurable_mk
  have hrep := hf.ae_eq_mk
  have hbound := mixedLpNorm_two_two_le_finite_mixed q r hq hr I hI D hD f hf
  have htfin := mixedL2_time_factor_lt_top q hq I hI
  have hsfin := mixedL2_space_factor_lt_top r hr D hD
  have hprodFactor :
      volume I ^ (((2 : ℝ≥0∞)⁻¹).toReal - (q⁻¹).toReal) *
        volume D ^ (((2 : ℝ≥0∞)⁻¹).toReal - (r⁻¹).toReal) < ∞ :=
    ENNReal.mul_lt_top htfin hsfin
  have hfin22 : mixedLpNorm 2 2 I D f < ∞ :=
    hbound.trans_lt (ENNReal.mul_lt_top hprodFactor hfin)
  have hprod : eLpNorm f 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) < ∞ := by
    have hfmprod : eLpNorm fm 2
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) < ∞ := by
      rw [← mixedLpNorm_two_two_eq_prod I D fm hfm]
      have hmix := mixedLpNorm_congr_ae 2 2 I D hrep
      rw [← hmix]
      exact hfin22
    exact (eLpNorm_congr_ae hrep).symm ▸ hfmprod
  rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
  exact hprod

end MathLeanDirichletHeatKernelBounds.Internal
