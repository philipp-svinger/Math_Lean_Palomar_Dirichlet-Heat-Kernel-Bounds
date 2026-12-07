/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-! Mixed indicator control by its space-time measure. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open scoped ENNReal

/-- Finite mixed indicator norms embed into a common finite exponent, where
Fubini identifies the resulting norm with the measure of the active set. -/
theorem mixedLpNorm_indicator_le_measure_power {d : ℕ}
    (Q P m : ℝ≥0∞)
    (hQ1 : 1 ≤ Q) (hP1 : 1 ≤ P)
    (hmTop : m < ∞) (hQm : Q ≤ m) (hPm : P ≤ m)
    (I : Set ℝ) (D : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞)
    (S : Set (SpaceTime d)) (hS : MeasurableSet S) :
    mixedLpNorm Q P I D (S.indicator (fun _ => (1 : ℝ))) ≤
      volume D ^ (1 / P.toReal - 1 / m.toReal) *
        volume I ^ (1 / Q.toReal - 1 / m.toReal) *
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D) S) ^
            (1 / m.toReal) := by
  have hm1 : 1 ≤ m := hQ1.trans hQm
  have hm0 : m ≠ 0 := ne_of_gt (zero_lt_one.trans_le hm1)
  have hmneTop : m ≠ ∞ := lt_top_iff_ne_top.mp hmTop
  have hmRealpos : 0 < m.toReal := ENNReal.toReal_pos hm0 hmneTop
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict D
  let χ : SpaceTime d → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hχ : Measurable χ := by
    dsimp [χ]
    exact measurable_const.indicator hS
  have hprodIndicator :
      eLpNorm χ m (μ.prod ν) = (μ.prod ν S) ^ (1 / m.toReal) := by
    change eLpNorm (S.indicator (fun _ => (1 : ℝ))) m (μ.prod ν) = _
    rw [eLpNorm_indicator_const hS.nullMeasurableSet hm0 hmneTop]
    simp
  have hiter :
      mixedLpNorm m m I D χ = (μ.prod ν S) ^ (1 / m.toReal) := by
    let E : ℝ → Set (Space d) := fun t => {x | (t, x) ∈ S}
    let F : ℝ → ℝ≥0∞ := fun t =>
      eLpNorm (fun x => χ (t, x)) m ν
    have hFmeas : Measurable F := by
      dsimp [F]
      exact measurable_spatial_eLpNorm m D χ hχ
    have hE (t : ℝ) : MeasurableSet (E t) := by
      dsimp [E]
      exact hS.preimage (Measurable.prodMk measurable_const measurable_id)
    have hsection (t : ℝ) :
        (fun x : Space d => χ (t, x)) =
          (E t).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hz : (t, x) ∈ S <;> simp [χ, E, hz]
    have hinner (t : ℝ) : F t = ν (E t) ^ (1 / m.toReal) := by
      dsimp [F]
      rw [hsection t]
      rw [eLpNorm_indicator_const (hE t).nullMeasurableSet hm0 hmneTop]
      simp
    have hpoint (t : ℝ) : ‖F t‖ₑ ^ m.toReal = ν (E t) := by
      rw [hinner t, eNorm_eq_self, ← ENNReal.rpow_mul,
        one_div_mul_cancel (ne_of_gt hmRealpos), ENNReal.rpow_one]
    have hlin :
        (∫⁻ t, ‖F t‖ₑ ^ m.toReal ∂μ) = μ.prod ν S := by
      calc
        _ = ∫⁻ t, ν (E t) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards with t
          exact hpoint t
        _ = μ.prod ν S := by
          symm
          rw [Measure.prod_apply hS]
          apply lintegral_congr_ae
          filter_upwards with t
          rfl
    unfold mixedLpNorm
    change eLpNorm F m μ = (μ.prod ν S) ^ (1 / m.toReal)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmneTop
      hFmeas.aestronglyMeasurable, hlin]
  have hdiag :
      mixedLpNorm m m I D χ =
        eLpNorm χ m ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod I D]
    exact hiter.trans hprodIndicator.symm
  let dGain : ℝ≥0∞ := volume D ^ (1 / P.toReal - 1 / m.toReal)
  let iGain : ℝ≥0∞ := volume I ^ (1 / Q.toReal - 1 / m.toReal)
  let activePower : ℝ≥0∞ :=
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D) S) ^ (1 / m.toReal)
  have hsmall : mixedLpNorm m m I D χ = activePower := by
    dsimp [activePower]
    calc
      mixedLpNorm m m I D χ =
          eLpNorm χ m ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := hdiag
      _ = ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D) S) ^
          (1 / m.toReal) := by
            change eLpNorm (S.indicator (fun _ => (1 : ℝ))) m
              ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) = _
            rw [eLpNorm_indicator_const hS.nullMeasurableSet hm0 hmneTop]
            simp
  have hspace : mixedLpNorm Q P I D χ ≤ dGain * mixedLpNorm Q m I D χ := by
    dsimp [dGain]
    exact mixedLpNorm_space_embedding Q P m hQ1 hP1 hPm I D hD χ hχ
  have htime : mixedLpNorm Q m I D χ ≤ mixedLpNorm m m I D χ * iGain := by
    dsimp [iGain]
    exact mixedLpNorm_time_embedding Q m m hQ1 hQm I hI D χ hχ
  calc
    mixedLpNorm Q P I D (S.indicator (fun _ => (1 : ℝ))) ≤
        dGain * mixedLpNorm Q m I D χ := hspace
    _ ≤ dGain * (mixedLpNorm m m I D χ * iGain) :=
      mul_le_mul_right htime dGain
    _ = dGain * iGain * activePower := by
      rw [hsmall]
      calc
        _ = dGain * (iGain * activePower) := by rw [mul_comm activePower iGain]
        _ = (dGain * iGain) * activePower := (mul_assoc _ _ _).symm

end MathLeanDirichletHeatKernelBounds.Internal.Interior
