/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar logarithmic cutoff inequalities, including zero cutoff values where the minimum square
weight vanishes. See Kassmann–Weidner, equation `logaux4`. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem min_sq_mul_log_sub_sq_ge_of_pos_of_le
    {a b t s : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (ht : 0 < t) (hs : 0 < s) :
    min (a ^ 2) (b ^ 2) * (Real.log t - Real.log s) ^ 2 ≥
      (1 / 2 : ℝ) * min (a ^ 2) (b ^ 2) *
        (Real.log (t / a) - Real.log (s / b)) ^ 2 - (a - b) ^ 2 := by
  have hlog_nonneg : 0 ≤ a * (Real.log b - Real.log a) :=
    mul_nonneg ha.le (sub_nonneg.mpr (Real.log_le_log ha hab))
  have hlog_le : a * (Real.log b - Real.log a) ≤ b - a := by
    calc
      a * (Real.log b - Real.log a) = a * Real.log (b / a) := by
        rw [Real.log_div hb.ne' ha.ne']
      _ ≤ a * (b / a - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
      _ = b - a := by
        rw [mul_sub, mul_div_cancel₀ b ha.ne', mul_one]
  have hlog_sq : (a * (Real.log b - Real.log a)) ^ 2 ≤ (b - a) ^ 2 :=
    (sq_le_sq₀ hlog_nonneg (sub_nonneg.mpr hab)).2 hlog_le
  have hsum :
      (a * (Real.log t - Real.log s) + a * (Real.log b - Real.log a)) ^ 2 ≤
        2 * ((a * (Real.log t - Real.log s)) ^ 2 +
          (a * (Real.log b - Real.log a)) ^ 2) := add_sq_le
  have hratio :
      a * (Real.log (t / a) - Real.log (s / b)) =
        a * (Real.log t - Real.log s) + a * (Real.log b - Real.log a) := by
    rw [Real.log_div ht.ne' ha.ne', Real.log_div hs.ne' hb.ne']
    ring
  have hbound :
      (a * (Real.log (t / a) - Real.log (s / b))) ^ 2 ≤
        2 * ((a * (Real.log t - Real.log s)) ^ 2 + (b - a) ^ 2) := by
    rw [hratio]
    linarith only [hsum, hlog_sq]
  rw [min_eq_left ((sq_le_sq₀ ha.le hb.le).2 hab)]
  nlinarith only [hbound]

/-- The logarithmic cutoff estimate `logaux4`, with its exact coefficients and
nonnegative cutoff carrier, including either cutoff equal to zero. -/
theorem min_sq_mul_log_sub_sq_ge
    {a b t s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (hs : 0 < s) :
    min (a ^ 2) (b ^ 2) * (Real.log t - Real.log s) ^ 2 ≥
      (1 / 2 : ℝ) * min (a ^ 2) (b ^ 2) *
        (Real.log (t / a) - Real.log (s / b)) ^ 2 - (a - b) ^ 2 := by
  by_cases ha0 : a = 0
  · have hweight : min (a ^ 2) (b ^ 2) = 0 := by
      rw [ha0, zero_pow (by decide : (2 : ℕ) ≠ 0), min_eq_left (sq_nonneg b)]
    rw [hweight]
    nlinarith only [sq_nonneg (a - b)]
  by_cases hb0 : b = 0
  · have hweight : min (a ^ 2) (b ^ 2) = 0 := by
      rw [hb0, zero_pow (by decide : (2 : ℕ) ≠ 0), min_eq_right (sq_nonneg a)]
    rw [hweight]
    nlinarith only [sq_nonneg (a - b)]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  rcases le_total a b with hab | hba
  · exact min_sq_mul_log_sub_sq_ge_of_pos_of_le ha_pos hb_pos hab ht hs
  · have h := min_sq_mul_log_sub_sq_ge_of_pos_of_le hb_pos ha_pos hba hs ht
    rw [min_comm (b ^ 2) (a ^ 2),
      sub_sq_comm (Real.log s) (Real.log t),
      sub_sq_comm (Real.log (s / b)) (Real.log (t / a)), sub_sq_comm b a] at h
    exact h

end MathLeanDirichletHeatKernelBounds.Internal.Interior
