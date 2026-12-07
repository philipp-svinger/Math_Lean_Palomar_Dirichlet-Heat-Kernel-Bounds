/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! Scalar rescaling and budget comparison for the parabolic Hölder estimates. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- Remove the radius factors from a parabolic Hölder bound and combine the
local and tail budgets into one coefficient. -/
theorem comparison_holder_rescale_bound
    {r s gamma x t C B T M a W : ℝ}
    (hr : 0 < r) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hW : W ≤ T * M)
    (ha : a ≤ C * (B * M + W) *
      ((x / r) ^ gamma + (t / r ^ (2 * s)) ^ (gamma / (2 * s)))) :
    a ≤ C * (B + T) * ((r ^ gamma)⁻¹ + ((r ^ (2 * s)) ^ (gamma / (2 * s)))⁻¹ + 1) * M *
      (x ^ gamma + t ^ (gamma / (2 * s))) := by
  let A := (r ^ gamma)⁻¹
  let D := ((r ^ (2 * s)) ^ (gamma / (2 * s)))⁻¹
  have hR : 0 ≤ r ^ (2 * s) := Real.rpow_nonneg hr.le _
  have hD : 0 ≤ D := inv_nonneg.mpr (Real.rpow_nonneg hR _)
  have hA : 0 ≤ A := inv_nonneg.mpr (Real.rpow_nonneg hr.le _)
  have hA' : A ≤ A + D + 1 :=
    (le_add_of_nonneg_right hD).trans (le_add_of_nonneg_right zero_le_one)
  have hD' : D ≤ A + D + 1 :=
    (le_add_of_nonneg_left hA).trans (le_add_of_nonneg_right zero_le_one)
  have hgap : (x / r) ^ gamma + (t / r ^ (2 * s)) ^ (gamma / (2 * s)) ≤
      (A + D + 1) * (x ^ gamma + t ^ (gamma / (2 * s))) := by
    rw [Real.div_rpow hx hr.le, Real.div_rpow ht hR]
    simp only [div_eq_mul_inv]
    calc
      _ ≤ x ^ gamma * (A + D + 1) + t ^ (gamma / (2 * s)) * (A + D + 1) := add_le_add
        (mul_le_mul_of_nonneg_left hA' (Real.rpow_nonneg hx _))
        (mul_le_mul_of_nonneg_left hD' (Real.rpow_nonneg ht _))
      _ = _ := (add_mul _ _ _).symm.trans (mul_comm _ _)
  have hbudget : C * (B * M + W) ≤ C * (B + T) * M := by
    calc
      _ ≤ C * (B * M + T * M) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hW) hC
      _ = _ := by ring
  calc
    a ≤ _ := ha
    _ ≤ (C * (B + T) * M) * ((x / r) ^ gamma + (t / r ^ (2 * s)) ^ (gamma / (2 * s))) :=
      mul_le_mul_of_nonneg_right hbudget
        (add_nonneg (Real.rpow_nonneg (div_nonneg hx hr.le) _)
          (Real.rpow_nonneg (div_nonneg ht hR) _))
    _ ≤ (C * (B + T) * M) * ((A + D + 1) * (x ^ gamma + t ^ (gamma / (2 * s)))) :=
      mul_le_mul_of_nonneg_left hgap (mul_nonneg (mul_nonneg hC (add_nonneg hB hT)) hM)
    _ = _ := by dsimp only [A, D]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
