/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LogarithmicCutoffAlgebra
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LogReciprocalCoercivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pointwise reciprocal testing for the symmetric-kernel specialization of
KW2022I, Lemma `MSgen2` (source lines 1431–1476).
The minimum square weight permits zero cutoffs without interpreting their logs
as ordinary logarithms of positive numbers. No PDE or time premise is used.
-/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem reciprocal_test_pair_quadratic_of_le
    {a b tau sigma : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ tau) (hs : 0 ≤ sigma) (hba : b ≤ a) :
    (1 / 2 : ℝ) * min (tau ^ 2) (sigma ^ 2) * (a - b) ^ 2 / (a * b) ≤
      (a - b) * (sigma ^ 2 / b - tau ^ 2 / a) + 2 * (tau - sigma) ^ 2 := by
  have hd : 0 ≤ a - b := sub_nonneg.mpr hba
  have hclear :
      ((a - b) * (sigma ^ 2 / b - tau ^ 2 / a)) * (a * b) =
        (a - b) * (a * sigma ^ 2 - b * tau ^ 2) := by
    field_simp [ha.ne', hb.ne']
  have hpoly :
      0 ≤ 2 * ((a - b) * (a * sigma ^ 2 - b * tau ^ 2) +
        2 * (tau - sigma) ^ 2 * (a * b)) -
        min (tau ^ 2) (sigma ^ 2) * (a - b) ^ 2 := by
    rcases le_total tau sigma with hts | hst
    · have hsq : tau ^ 2 ≤ sigma ^ 2 := (sq_le_sq₀ ht hs).2 hts
      have hdiff : 0 ≤ sigma ^ 2 - tau ^ 2 := sub_nonneg.mpr hsq
      rw [min_eq_left hsq]
      calc
        0 ≤ tau ^ 2 * (a - b) ^ 2 +
            2 * a * (a - b) * (sigma ^ 2 - tau ^ 2) +
            4 * (a * b) * (tau - sigma) ^ 2 := by positivity
        _ = 2 * ((a - b) * (a * sigma ^ 2 - b * tau ^ 2) +
            2 * (tau - sigma) ^ 2 * (a * b)) -
            tau ^ 2 * (a - b) ^ 2 := by ring
    · have hsq : sigma ^ 2 ≤ tau ^ 2 := (sq_le_sq₀ hs ht).2 hst
      rw [min_eq_right hsq]
      calc
        0 ≤ (sigma * (a - b) - 2 * b * (tau - sigma)) ^ 2 +
            2 * b * (a - b) * (tau - sigma) ^ 2 := by positivity
        _ = 2 * ((a - b) * (a * sigma ^ 2 - b * tau ^ 2) +
            2 * (tau - sigma) ^ 2 * (a * b)) -
            sigma ^ 2 * (a - b) ^ 2 := by ring
  apply (div_le_iff₀ (mul_pos ha hb)).2
  rw [add_mul, hclear]
  nlinarith only [hpoly]

private theorem reciprocal_test_pair_quadratic
    {a b tau sigma : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ tau) (hs : 0 ≤ sigma) :
    (1 / 2 : ℝ) * min (tau ^ 2) (sigma ^ 2) * (a - b) ^ 2 / (a * b) ≤
      (a - b) * (sigma ^ 2 / b - tau ^ 2 / a) + 2 * (tau - sigma) ^ 2 := by
  rcases le_total b a with hba | hab
  · exact reciprocal_test_pair_quadratic_of_le ha hb ht hs hba
  · have h := reciprocal_test_pair_quadratic_of_le hb ha hs ht hab
    rw [min_comm (sigma ^ 2) (tau ^ 2), sub_sq_comm b a,
      sub_sq_comm sigma tau, mul_comm b a] at h
    convert h using 1
    ring

/-- Exact pointwise logarithmic energy bound for the test pair
`phi = -cutoff²/U`, with positive solution scalars and nonnegative cutoffs.
The coefficients are `1/4` and `3`; either cutoff may vanish. -/
theorem min_sq_mul_log_div_sub_sq_le_reciprocal_test_pair
    {a b tau sigma : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ tau) (hs : 0 ≤ sigma) :
    (1 / 4 : ℝ) * min (tau ^ 2) (sigma ^ 2) *
        (Real.log (a / tau) - Real.log (b / sigma)) ^ 2 ≤
      (a - b) * (sigma ^ 2 / b - tau ^ 2 / a) + 3 * (tau - sigma) ^ 2 := by
  have hw : 0 ≤ min (tau ^ 2) (sigma ^ 2) :=
    le_min (sq_nonneg tau) (sq_nonneg sigma)
  have hlog := mul_le_mul_of_nonneg_left (log_sub_sq_le_sq_div_mul a b ha hb)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hw)
  have hquad := reciprocal_test_pair_quadratic ha hb ht hs
  rw [mul_div_assoc] at hquad
  have hcut := min_sq_mul_log_sub_sq_ge ht hs ha hb
  nlinarith only [hlog, hquad, hcut, sq_nonneg (tau - sigma)]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
