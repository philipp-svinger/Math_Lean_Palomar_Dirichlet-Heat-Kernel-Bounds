/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Indicator mixed-norm scaling and the finite-cylinder power gain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Scaling both mixed exponents by a positive real exponent scales the
indicator norm by that exponent. This includes the zero and infinite exponent
endpoints. -/
theorem mixedLpNorm_indicator_scaled_exponents {d : ℕ}
    (q r : ℝ≥0∞) (a : ℝ) (ha : 0 < a)
    (I : Set ℝ) (D : Set (Space d)) (S : Set (SpaceTime d))
    (hS : MeasurableSet S) :
    mixedLpNorm q r I D (S.indicator (fun _ => (1 : ℝ))) =
      mixedLpNorm (q * ENNReal.ofReal a) (r * ENNReal.ofReal a)
        I D (S.indicator (fun _ => (1 : ℝ))) ^ a := by
  let χ : SpaceTime d → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hχmeas : Measurable χ := by
    dsimp [χ]
    exact measurable_const.indicator hS
  have hχpower : (fun z => ‖χ z‖ ^ a) = χ := by
    funext z
    by_cases hz : z ∈ S
    · simp [χ, hz]
    · simp [χ, hz, ha.ne']
  calc
    mixedLpNorm q r I D χ =
        mixedLpNorm q r I D (fun z => ‖χ z‖ ^ a) :=
      congrArg (mixedLpNorm q r I D) hχpower.symm
    _ = mixedLpNorm (q * ENNReal.ofReal a) (r * ENNReal.ofReal a)
        I D χ ^ a :=
      mixedLpNorm_norm_rpow q r a ha I D χ hχmeas

/-- The indicator norm at the smaller exponents, squared, is bounded by the
finite-cylinder volume gain times the larger-exponent indicator norm. -/
theorem mixedLpNorm_indicator_tilde_sq_bound {d : ℕ}
    (Q P : ℝ≥0∞) (hQ0 : Q ≠ 0) (hQtop : Q ≠ ∞)
    (hP0 : P ≠ 0) (hPtop : P ≠ ∞)
    (κ : ℝ) (hκ : 0 < κ)
    (I : Set ℝ) (D : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞)
    (S : Set (SpaceTime d)) (hS : MeasurableSet S) :
    (mixedLpNorm (Q / ENNReal.ofReal (1 + 2 * κ))
      (P / ENNReal.ofReal (1 + 2 * κ)) I D
      (S.indicator (fun _ => (1 : ℝ)))) ^ 2 ≤
      (volume D ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)) ^ (2 * κ) *
        (mixedLpNorm Q P I D
          (S.indicator (fun _ => (1 : ℝ)))) ^ (2 * (1 + κ)) := by
  let χ : SpaceTime d → ℝ := S.indicator (fun _ => (1 : ℝ))
  let a : ℝ := 1 + 2 * κ
  let b : ℝ := 2 * (1 + κ)
  let e : ℝ := 2 * κ
  let U : ℝ≥0∞ := Q / ENNReal.ofReal a
  let V : ℝ≥0∞ := P / ENNReal.ofReal a
  let H : ℝ≥0∞ := mixedLpNorm Q P I D χ
  let B : ℝ≥0∞ := volume D ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)
  change (mixedLpNorm U V I D χ) ^ 2 ≤ B ^ e * H ^ b
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have hb : 0 < b := by
    dsimp [b]
    linarith
  have he : 0 < e := by
    dsimp [e]
    linarith
  have hdenPos : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha
  have hden0 : ENNReal.ofReal a ≠ 0 := ne_of_gt hdenPos
  have hdenTop : ENNReal.ofReal a ≠ ∞ := ENNReal.ofReal_ne_top
  have hbound : H ≤ B := by
    change mixedLpNorm Q P I D χ ≤
      volume D ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)
    exact (mixedLpNorm_indicator_const_one_bound Q P hQ0 hQtop hP0 hPtop
      I D hI hD S hS).1
  have hDpow : volume D ^ (1 / P.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg zero_le_one ENNReal.toReal_nonneg) hD.ne
  have hIpow : volume I ^ (1 / Q.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg zero_le_one ENNReal.toReal_nonneg) hI.ne
  have hBfinite : B < ∞ := by
    dsimp [B]
    exact ENNReal.mul_lt_top hDpow hIpow
  have hHfinite : H < ∞ := lt_of_le_of_lt hbound hBfinite
  have hUcancel : U * ENNReal.ofReal a = Q := by
    dsimp [U]
    exact ENNReal.div_mul_cancel hden0 hdenTop
  have hVcancel : V * ENNReal.ofReal a = P := by
    dsimp [V]
    exact ENNReal.div_mul_cancel hden0 hdenTop
  have hscaled := mixedLpNorm_indicator_scaled_exponents U V a ha I D S hS
  have hnorm : mixedLpNorm U V I D χ = H ^ a := by
    calc
      mixedLpNorm U V I D χ =
          mixedLpNorm (U * ENNReal.ofReal a) (V * ENNReal.ofReal a)
            I D χ ^ a := hscaled
      _ = H ^ a := by rw [hUcancel, hVcancel]
  have hsquare : (mixedLpNorm U V I D χ) ^ 2 = H ^ (2 * a) := by
    calc
      (mixedLpNorm U V I D χ) ^ 2 = (H ^ a) ^ 2 := by rw [hnorm]
      _ = H ^ (a + a) := by
        rw [pow_two]
        exact (ENNReal.rpow_add_of_add_pos hHfinite.ne a a (add_pos ha ha)).symm
      _ = H ^ (2 * a) := congrArg (fun x : ℝ => H ^ x) (by dsimp [a]; ring)
  have hsum : 2 * a = b + e := by
    dsimp [a, b, e]
    ring
  have hsplit : H ^ (2 * a) = H ^ b * H ^ e := by
    rw [hsum]
    exact ENNReal.rpow_add_of_add_pos hHfinite.ne b e (add_pos hb he)
  have hpowerBound : H ^ e ≤ B ^ e := ENNReal.rpow_le_rpow hbound he.le
  calc
    (mixedLpNorm U V I D χ) ^ 2 = H ^ b * H ^ e := by
      rw [hsquare, hsplit]
    _ = H ^ e * H ^ b := mul_comm _ _
    _ ≤ B ^ e * H ^ b := mul_le_mul_of_nonneg_right hpowerBound zero_le

end MathLeanDirichletHeatKernelBounds.Internal.Interior
