/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact scalar logarithmic coercivity for reciprocal testing. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Set

private theorem two_mul_log_le_sub_inv {r : ℝ} (hr : 1 ≤ r) :
    2 * Real.log r ≤ r - r⁻¹ := by
  let f : ℝ → ℝ := fun x => x - x⁻¹ - 2 * Real.log x
  have hd (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
      HasDerivAt f ((x - 1) ^ 2 / x ^ 2) x := by
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
    have hraw := ((hasDerivAt_id x).sub (hasDerivAt_inv hx0)).sub
      ((Real.hasDerivAt_log hx0).const_mul 2)
    change HasDerivAt f _ x at hraw
    convert hraw using 1
    field_simp [hx0]
    ring
  have hm : MonotoneOn f (Ici (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := hm (show (1 : ℝ) ∈ Ici (1 : ℝ) from le_rfl) hr hr
  dsimp [f] at h
  norm_num only [inv_one, Real.log_one, mul_zero, sub_self, sub_zero] at h
  linarith only [h]

private theorem log_sub_sq_le_mul_sub_inv_of_le {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (Real.log a - Real.log b) ^ 2 ≤ (a - b) * (b⁻¹ - a⁻¹) := by
  let r := Real.sqrt (b / a)
  have hr0 : 0 < r := Real.sqrt_pos.2 (div_pos hb ha)
  have hr1 : 1 ≤ r := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      (le_of_lt (div_pos hb ha))).2
    norm_num only [one_pow]
    exact (le_div_iff₀ ha).2 (by simpa only [one_mul] using hab)
  have hrsq : r ^ 2 = b / a := Real.sq_sqrt (le_of_lt (div_pos hb ha))
  have hb_eq : b = a * r ^ 2 := by
    calc
      b = (b / a) * a := (div_mul_cancel₀ b ha.ne').symm
      _ = a * r ^ 2 := by rw [← hrsq]; ring
  have hlog : Real.log b - Real.log a = 2 * Real.log r := by
    calc
      Real.log b - Real.log a = Real.log (b / a) :=
        (Real.log_div hb.ne' ha.ne').symm
      _ = Real.log (r ^ 2) := congrArg Real.log hrsq.symm
      _ = 2 * Real.log r := Real.log_pow r 2
  have hlin := two_mul_log_le_sub_inv hr1
  have hlog0 : 0 ≤ 2 * Real.log r :=
    mul_nonneg (by norm_num) (Real.log_nonneg hr1)
  have hsq : (2 * Real.log r) ^ 2 ≤ (r - r⁻¹) ^ 2 :=
    (sq_le_sq₀ hlog0 (hlog0.trans hlin)).2 hlin
  have hid : (r - r⁻¹) ^ 2 = (b - a) * (a⁻¹ - b⁻¹) := by
    rw [hb_eq]
    field_simp [ha.ne', hr0.ne']
  rw [hid] at hsq
  have hlog' : Real.log a - Real.log b = -(2 * Real.log r) := by
    linarith only [hlog]
  rw [hlog', neg_sq]
  calc
    (2 * Real.log r) ^ 2 ≤ (b - a) * (a⁻¹ - b⁻¹) := hsq
    _ = (a - b) * (b⁻¹ - a⁻¹) := by ring

/-- The exact constant-one logarithmic entropy coercivity for positive scalars.
This is the reciprocal/logarithmic specialization of KW2022I, `genaux1`. -/
theorem log_sub_sq_le_mul_sub_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Real.log a - Real.log b) ^ 2 ≤ (a - b) * (b⁻¹ - a⁻¹) := by
  rcases le_total a b with hab | hba
  · exact log_sub_sq_le_mul_sub_inv_of_le ha hb hab
  · have h := log_sub_sq_le_mul_sub_inv_of_le hb ha hba
    convert h using 1 <;> ring

/-- The equivalent division form, with the same two positivity hypotheses. -/
theorem log_sub_sq_le_sq_div_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Real.log a - Real.log b) ^ 2 ≤ (a - b) ^ 2 / (a * b) := by
  have hid : (a - b) * (b⁻¹ - a⁻¹) = (a - b) ^ 2 / (a * b) := by
    field_simp [ha.ne', hb.ne']
  rw [← hid]
  exact log_sub_sq_le_mul_sub_inv a b ha hb

end MathLeanDirichletHeatKernelBounds.Internal.Interior
