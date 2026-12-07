/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetMeasure
import MathLeanDirichletHeatKernelBounds.Internal.Interior.IndicatorMeasureEmbedding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A cylinder mass bound from global mixed norm and active-set measure. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open scoped ENNReal NNReal

/-- An actual cylinder-supported function has its squared mass controlled by its
whole-space mixed norm and the measure of its support. -/
theorem active_mass_le_mixed_norm_sq_mul_measure_power {d : ℕ}
    (p a : ℝ≥0∞) (_hpTop : p < ∞) (haTop : a < ∞)
    (_hp1 : 1 ≤ p) (ha1 : 1 ≤ a) [ENNReal.HolderTriple p a 2]
    (I : Set ℝ) (D : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞)
    (S : Set (SpaceTime d)) (hS : MeasurableSet S)
    (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (hwN : mixedLpNorm p p I Set.univ w < ∞)
    (hsupport : S.indicator w =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ D)] w) :
    (∫⁻ z in I ×ˢ D, ENNReal.ofReal (w z ^ 2)) ≤
      (mixedLpNorm p p I Set.univ w) ^ 2 *
        (((volume : Measure (SpaceTime d)).restrict (I ×ˢ D) S) ^
          (2 / a.toReal)) := by
  let μcyl : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  let wm : SpaceTime d → ℝ := hw.mk w
  let χ : SpaceTime d → ℝ := S.indicator (fun _ => (1 : ℝ))
  let G : SpaceTime d → ℝ := fun z => wm z * χ z
  have hwm : Measurable wm := hw.measurable_mk
  have hχ : Measurable χ := by
    dsimp [χ]
    exact measurable_const.indicator hS
  have hG : Measurable G := hwm.mul hχ
  have hwholeRep : w =ᵐ[((volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ))] wm := hw.ae_eq_mk
  have hrestrict : μcyl ≤ (volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ) := by
    dsimp [μcyl]
    exact Measure.restrict_mono
      (Set.prod_mono (Subset.refl I) (subset_univ D)) le_rfl
  have hwCyl : w =ᵐ[μcyl] wm :=
    hwholeRep.filter_mono (ae_mono hrestrict)
  have hwmCyl : wm =ᵐ[μcyl] w := hwCyl.symm
  have hglobalEq : mixedLpNorm p p I Set.univ w =
      mixedLpNorm p p I Set.univ wm := by
    exact mixedLpNorm_congr_ae p p I Set.univ hwholeRep
  have hglobalModelFinite : mixedLpNorm p p I Set.univ wm < ∞ := by
    rw [← hglobalEq]
    exact hwN
  have hlocalModelLe : mixedLpNorm p p I D wm ≤
      mixedLpNorm p p I Set.univ wm :=
    mixedLpNorm_mono_space p p I (subset_univ D) wm hwm
  have hlocalModelFinite : mixedLpNorm p p I D wm < ∞ :=
    lt_of_le_of_lt hlocalModelLe hglobalModelFinite
  have ha0 : a ≠ 0 := ne_of_gt (zero_lt_one.trans_le ha1)
  have hatop : a ≠ ∞ := lt_top_iff_ne_top.mp haTop
  have hindicatorFinite := mixedLpNorm_indicator_const_one_bound a a
    ha0 hatop ha0 hatop I D hI hD S hS
  have hχN : mixedLpNorm a a I D χ < ∞ := by
    simpa [χ] using hindicatorFinite.2
  have hχmeasure := mixedLpNorm_indicator_le_measure_power a a a
    ha1 ha1 haTop le_rfl le_rfl I D hI hD S hS
  have hχmeasure' : mixedLpNorm a a I D χ ≤ μcyl S ^ (1 / a.toReal) := by
    simpa [χ, μcyl] using hχmeasure
  have hholder : mixedLpNorm 2 2 I D G ≤
      mixedLpNorm p p I D wm * mixedLpNorm a a I D χ := by
    simpa [G] using mixedLpNorm_mul_le p a 2 p a 2
      (by norm_num) (by norm_num) I D wm χ hwm hχ
      hlocalModelFinite hχN
  have hGsupport : G =ᵐ[μcyl] w := by
    filter_upwards [hwmCyl, hsupport] with z hzw hsw
    by_cases hz : z ∈ S
    · simp [G, χ, hz, hzw]
    · have hwzero : w z = 0 := by
        simpa [hz] using hsw.symm
      simp [G, χ, hz, hwzero]
  have hmassG : (mixedLpNorm 2 2 I D G) ^ 2 =
      ∫⁻ z in I ×ˢ D, ENNReal.ofReal (G z ^ 2) := by
    rw [mixedLpNorm_two_two_eq_prod I D G hG]
    rw [spacetime_restrict_eq_prod I D]
    have hGprod : AEStronglyMeasurable G
        (((volume : Measure ℝ).restrict I).prod
          ((volume : Measure (Space d)).restrict D)) := by
      rw [← spacetime_restrict_eq_prod I D]
      exact hG.aestronglyMeasurable
    have hpow := eLpNorm_nnreal_pow_eq_lintegral
      (μ := ((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d)).restrict D))
      (f := G) (p := (2 : ℝ≥0)) (by norm_num) hGprod
    norm_num at hpow
    rw [hpow]
    apply lintegral_congr
    intro z
    calc
      ‖G z‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (‖G z‖ ^ 2) := by
        rw [ENNReal.ofReal_pow (norm_nonneg (G z)), ofReal_norm]
      _ = ENNReal.ofReal (G z ^ 2) := by
        congr 1
        simp only [Real.norm_eq_abs, sq_abs]
  have hmassEq : (∫⁻ z in I ×ˢ D, ENNReal.ofReal (w z ^ 2)) =
      ∫⁻ z in I ×ˢ D, ENNReal.ofReal (G z ^ 2) := by
    apply lintegral_congr_ae
    filter_upwards [hGsupport] with z hzw
    rw [hzw]
  have hlocalActual : mixedLpNorm p p I D wm ≤
      mixedLpNorm p p I Set.univ w := hlocalModelLe.trans_eq hglobalEq.symm
  have hχsq : (mixedLpNorm a a I D χ) ^ 2 ≤
      (μcyl S ^ (1 / a.toReal)) ^ 2 :=
    pow_le_pow_left₀ (by simp) hχmeasure' 2
  have hmeasurePower : (μcyl S ^ (1 / a.toReal)) ^ 2 =
      μcyl S ^ (2 / a.toReal) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    ring
  calc
    (∫⁻ z in I ×ˢ D, ENNReal.ofReal (w z ^ 2)) =
        (mixedLpNorm 2 2 I D G) ^ 2 := hmassEq.trans hmassG.symm
    _ ≤ (mixedLpNorm p p I D wm * mixedLpNorm a a I D χ) ^ 2 :=
      pow_le_pow_left₀ (by simp) hholder 2
    _ = mixedLpNorm p p I D wm ^ 2 * mixedLpNorm a a I D χ ^ 2 :=
      by rw [mul_pow]
    _ ≤ mixedLpNorm p p I Set.univ w ^ 2 * μcyl S ^ (2 / a.toReal) := by
      exact mul_le_mul' (pow_le_pow_left₀ (by simp) hlocalActual 2)
        (hχsq.trans_eq hmeasurePower)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
