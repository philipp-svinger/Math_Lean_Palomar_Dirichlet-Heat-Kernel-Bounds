/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed near and far power bounds used in the exterior-density barrier. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set

/-- For a concave nonnegative power, the tangent at a positive point is
an upper bound on the whole nonnegative half-line. -/
theorem rpow_le_tangent_of_exponent_le_one {κ a b : ℝ}
    (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) :
    b ^ κ ≤ a ^ κ + κ * a ^ (κ - 1) * (b - a) := by
  let f (x : ℝ) := x ^ κ
  have hConcave := Real.concaveOn_rpow hκ hκ₁
  have hDeriv : HasDerivAt f (κ * a ^ (κ - 1)) a :=
    Real.hasDerivAt_rpow_const (Or.inl ha.ne')
  rcases lt_trichotomy b a with h | rfl | h
  · have hSlope := hConcave.le_slope_of_hasDerivAt hb ha.le h hDeriv
    rw [slope_def_field] at hSlope
    have hMul := (le_div_iff₀ (sub_pos.mpr h)).mp hSlope
    change κ * a ^ (κ - 1) * (a - b) ≤ a ^ κ - b ^ κ at hMul
    nlinarith only [hMul]
  · simp only [sub_self, mul_zero, add_zero, le_rfl]
  · have hSlope := hConcave.slope_le_of_hasDerivAt ha.le hb h hDeriv
    rw [slope_def_field] at hSlope
    have hMul := (div_le_iff₀ (sub_pos.mpr h)).mp hSlope
    change b ^ κ - a ^ κ ≤ κ * a ^ (κ - 1) * (b - a) at hMul
    linarith only [hMul]

private theorem inv_le_three_halves_inv_of_two_thirds_le {a D : ℝ}
    (ha : 0 < a) (hD : 0 < D) (h : (2 / 3 : ℝ) * D ≤ a) :
    a⁻¹ ≤ (3 / 2 : ℝ) * D⁻¹ := by
  apply (inv_le_iff_one_le_mul₀ ha).mpr
  rw [show (3 / 2 : ℝ) * D⁻¹ * a = ((3 / 2) * a) / D by ring]
  exact (le_div_iff₀ hD).mpr (by rw [one_mul]; linarith only [h])

/-- Concavity transfers the upper quadratic second difference to the
power with an explicit factor of its small exponent. -/
theorem boundaryDistance_power_near_secondDifference_le {κ a b c D H C : ℝ}
    (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hD : 0 < D) (hC : 0 ≤ C)
    (ha : (2 / 3 : ℝ) * D ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hQuad : b + c - (a + a) ≤ C * H ^ 2 / D) :
    b ^ κ + c ^ κ - (a ^ κ + a ^ κ) ≤
      (3 / 2 : ℝ) * C * κ * a ^ κ * (H / D) ^ 2 := by
  have ha' := (mul_pos (by norm_num : (0 : ℝ) < 2 / 3) hD).trans_le ha
  have hT := add_le_add (rpow_le_tangent_of_exponent_le_one hκ hκ₁ ha' hb)
    (rpow_le_tangent_of_exponent_le_one hκ hκ₁ ha' hc)
  have hInv := inv_le_three_halves_inv_of_two_thirds_le ha' hD ha
  calc
    _ ≤ κ * a ^ (κ - 1) * (b + c - (a + a)) := by nlinarith only [hT]
    _ ≤ κ * a ^ (κ - 1) * (C * H ^ 2 / D) :=
      mul_le_mul_of_nonneg_left hQuad (by positivity)
    _ = (κ * a ^ κ * (C * H ^ 2 / D)) * a⁻¹ := by
      rw [Real.rpow_sub_one ha'.ne']
      ring
    _ ≤ (κ * a ^ κ * (C * H ^ 2 / D)) * ((3 / 2 : ℝ) * D⁻¹) :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by ring

/-- Outside the small depth ball, growth of the power above its center
value has an explicit small-exponent factor and a subcritical far power. -/
theorem boundaryDistance_power_far_increment_le {κ s a b D H : ℝ}
    (hs : 0 < s) (hκ : 0 ≤ κ) (hκs : κ ≤ s)
    (hD : 0 < D) (hFar : D / 6 ≤ H) (ha : (2 / 3 : ℝ) * D ≤ a)
    (hb : 0 ≤ b) (hLip : b ≤ a + 2 * H) :
    b ^ κ - a ^ κ ≤ (κ / s) * a ^ κ * (9 : ℝ) ^ s * (H / D) ^ s := by
  have ha' := (mul_pos (by norm_num : (0 : ℝ) < 2 / 3) hD).trans_le ha
  have hH : 0 ≤ H := (by positivity : 0 ≤ D / 6).trans hFar
  let t := 1 + 3 * H / D
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hScale : b ≤ a * t := by
    have h := mul_le_mul_of_nonneg_right ha (show 0 ≤ 3 * H / D by positivity)
    have htScale : (2 / 3 : ℝ) * D * (3 * H / D) = 2 * H := by
      field_simp [hD.ne']
    rw [htScale] at h
    exact hLip.trans (by dsimp only [t]; rw [mul_add, mul_one]; exact add_le_add le_rfl h)
  have hHigh : t ≤ 9 * (H / D) := by
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mp hFar
    have hLower : 1 ≤ 6 * (H / D) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hD).mpr (by rw [one_mul]; exact h.trans_eq (mul_comm _ _))
    calc
      t = 1 + 3 * (H / D) := by dsimp only [t]; ring
      _ ≤ _ := by linarith only [hLower]
  have hRatio : 0 ≤ κ / s := div_nonneg hκ hs.le
  have hRatio₁ : κ / s ≤ 1 := (div_le_one hs).mpr hκs
  have hPowT : t ^ κ ≤ 1 + κ / s * t ^ s := by
    have h := rpow_le_tangent_of_exponent_le_one hRatio hRatio₁ (by norm_num : (0 : ℝ) < 1)
      (Real.rpow_nonneg ht s)
    rw [Real.one_rpow, Real.one_rpow, mul_one, ← Real.rpow_mul ht,
      show s * (κ / s) = κ by field_simp [hs.ne']] at h
    exact h.trans (by linarith only [hRatio])
  have hInc : b ^ κ - a ^ κ ≤ (κ / s) * a ^ κ * t ^ s := by
    have h := Real.rpow_le_rpow hb hScale hκ
    rw [Real.mul_rpow ha'.le ht] at h
    have h' := mul_le_mul_of_nonneg_left hPowT (Real.rpow_nonneg ha'.le κ)
    nlinarith only [h, h']
  have hPower := Real.rpow_le_rpow ht hHigh hs.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) (div_nonneg hH hD.le)] at hPower
  exact hInc.trans ((mul_le_mul_of_nonneg_left hPower (by positivity)).trans_eq (by ring))

end MathLeanDirichletHeatKernelBounds.Internal
