/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative of the norm to a power in (1,2] is globally Hölder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open scoped InnerProductSpace ENNReal
open Metric Set

private theorem rpow_sub_one_mul_self {a α : ℝ} (ha : 0 ≤ a) (hα : 0 < α) :
    a ^ (α - 1) * a = a ^ α := by
  calc
    _ = a ^ (α - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = a ^ ((α - 1) + 1) :=
      (Real.rpow_add' ha (by simpa only [sub_add_cancel] using hα.ne')).symm
    _ = _ := by rw [sub_add_cancel]

private theorem radial_power_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) (x : E) :
    ‖‖x‖ ^ (α - 1) • x‖ = ‖x‖ ^ α := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact rpow_sub_one_mul_self (norm_nonneg _) hα

/-- The radial map with homogeneity `α` has a global Hölder bound. -/
theorem norm_radial_power_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (x y : E) :
    ‖(‖x‖ ^ (α - 1) • x) - (‖y‖ ^ (α - 1) • y)‖ ≤ 2 * ‖x - y‖ ^ α := by
  wlog hxy : ‖y‖ ≤ ‖x‖ generalizing x y
  · simpa only [norm_sub_rev] using this y x (le_of_not_ge hxy)
  let A (z : E) := ‖z‖ ^ (α - 1) • z
  let a := ‖x‖
  let b := ‖y‖
  let D := ‖x - y‖
  by_cases hD : D = 0
  · have h : x = y := sub_eq_zero.mp (norm_eq_zero.mp hD)
    rw [h, sub_self, norm_zero]
    positivity
  have hD₀ : 0 < D := lt_of_le_of_ne (norm_nonneg _) (fun h => hD h.symm)
  by_cases hFar : a ≤ D
  · have h₁ := Real.rpow_le_rpow (norm_nonneg x) hFar hα.le
    have h₂ := Real.rpow_le_rpow (norm_nonneg y) (hxy.trans hFar) hα.le
    calc
      _ ≤ ‖A x‖ + ‖A y‖ := norm_sub_le _ _
      _ = a ^ α + b ^ α := by simp only [A, radial_power_norm hα, a, b]
      _ ≤ _ := by linarith only [h₁, h₂]
  have hClose : D ≤ a := le_of_not_ge hFar
  by_cases hy : y = 0
  · subst y
    rw [smul_zero, sub_zero, radial_power_norm hα, sub_zero]
    have h := Real.rpow_nonneg (norm_nonneg x) α
    linarith only [h]
  have hb : 0 < b := norm_pos_iff.mpr hy
  have hExp : α - 1 ≤ 0 := sub_nonpos.mpr hα₁
  have hAnti : a ^ (α - 1) ≤ b ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hb hxy hExp
  let c := a ^ (α - 1)
  let e := b ^ (α - 1)
  have hc : 0 ≤ c := Real.rpow_nonneg (norm_nonneg x) _
  have hENorm : ‖c - e‖ = e - c := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hAnti), neg_sub]
  have hVec : A x - A y = c • (x - y) + (c - e) • y := by
    change c • x - e • y = _
    rw [smul_sub, sub_smul]
    abel
  have hDiff : a - b ≤ D := norm_sub_norm_le _ _
  have hPow : b ^ α ≤ a ^ α := Real.rpow_le_rpow (norm_nonneg y) hxy hα.le
  have hSecond : (e - c) * b ≤ c * (a - b) := by
    calc
      _ = b ^ α - c * b := by
        rw [sub_mul, rpow_sub_one_mul_self (norm_nonneg y) hα]
      _ ≤ a ^ α - c * b := sub_le_sub_right hPow _
      _ = _ := by rw [mul_sub, rpow_sub_one_mul_self (norm_nonneg x) hα]
  have hAB : c * D ≤ D ^ α := by
    calc
      _ ≤ D ^ (α - 1) * D :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hD₀ hClose hExp) hD₀.le
      _ = _ := rpow_sub_one_mul_self hD₀.le hα
  calc
    _ = ‖c • (x - y) + (c - e) • y‖ := congrArg norm hVec
    _ ≤ ‖c • (x - y)‖ + ‖(c - e) • y‖ := norm_add_le _ _
    _ = c * D + (e - c) * b := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hENorm]
    _ ≤ c * D + c * D :=
      add_le_add le_rfl (hSecond.trans (mul_le_mul_of_nonneg_left hDiff hc))
    _ ≤ _ := by linarith only [hAB]

/-- An explicit global bound for the derivative of the norm power. -/
theorem norm_fderiv_norm_rpow_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (x y : E) :
    ‖fderiv ℝ (fun z : E => ‖z‖ ^ (1 + α)) x -
      fderiv ℝ (fun z : E => ‖z‖ ^ (1 + α)) y‖ ≤
      (2 * (1 + α)) * ‖x - y‖ ^ α := by
  let A (z : E) := ‖z‖ ^ (α - 1) • z
  have hOne : 1 < 1 + α := by linarith only [hα]
  have hFormula (z : E) : fderiv ℝ (fun z : E => ‖z‖ ^ (1 + α)) z =
      (1 + α) • innerSL ℝ (A z) := by
    rw [fderiv_norm_rpow z hOne]
    simp only [A, map_smul, smul_smul]
    have he : 1 + α - 2 = α - 1 := by ring
    rw [he]
  rw [hFormula x, hFormula y, ← smul_sub, ← map_sub, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, abs_of_pos (show 0 < 1 + α by positivity)]
  calc
    _ ≤ (1 + α) * (2 * ‖x - y‖ ^ α) :=
      mul_le_mul_of_nonneg_left (norm_radial_power_sub_le hα hα₁ x y) (by positivity)
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal

end
