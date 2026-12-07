/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-! Parameter arithmetic for the open cylinders and exponent conventions. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open scoped ENNReal

/-- The real reciprocal of an extended nonnegative exponent, with `1 / ∞ = 0`. -/
def invExponent (p : ℝ≥0∞) : ℝ := (p⁻¹).toReal

@[simp] theorem invExponent_one : invExponent 1 = 1 := by
  simp [invExponent]

@[simp] theorem invExponent_two : invExponent 2 = (1 / 2 : ℝ) := by
  norm_num [invExponent]

@[simp] theorem invExponent_top : invExponent ⊤ = 0 := by
  simp [invExponent]

/-- The dimension assumption used by the supercritical embedding implies positive dimension. -/
theorem dimension_pos_of_two_mul_s_lt {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ)) : 0 < d := by
  have h : (0 : ℝ) < d := by linarith
  exact_mod_cast h

theorem radius_two_mul_s_pos {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    0 < R ^ (2 * s) := by
  have _ : 0 < 2 * s := by linarith
  exact Real.rpow_pos_of_pos hR _

theorem radius_two_mul_s_mono {s r R : ℝ} (hs : 0 < s)
    (hr : 0 < r) (h : r ≤ R) : r ^ (2 * s) ≤ R ^ (2 * s) := by
  apply Real.rpow_le_rpow (le_of_lt hr) h
  linarith

theorem radius_two_mul_s_strictMono {s r R : ℝ} (hs : 0 < s)
    (hr : 0 < r) (h : r < R) : r ^ (2 * s) < R ^ (2 * s) := by
  apply Real.rpow_lt_rpow (le_of_lt hr) h
  linarith

end MathLeanDirichletHeatKernelBounds.Internal
