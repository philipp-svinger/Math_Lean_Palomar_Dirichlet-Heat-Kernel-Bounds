/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic mean oscillation and comparison errors. These generic identities
provide the algebraic comparison step in the freezing/Campanato argument.
All ordinary square integrals are justified by actual L² membership first. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

/-- The true integral average minimizes the quadratic error on a finite
measure space. The exact excess is the mass times the squared mean shift. -/
theorem integral_sq_sub_const_eq_mean_error
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : MemLp f 2 μ) (c : ℝ) :
    (∫ x, (f x - c) ^ 2 ∂μ) =
      (∫ x, (f x - (⨍ y, f y ∂μ)) ^ 2 ∂μ) +
        μ.real univ * ((⨍ y, f y ∂μ) - c) ^ 2 := by
  let m : ℝ := ⨍ y, f y ∂μ
  have hcenter : MemLp (fun x => f x - m) 2 μ := hf.sub (memLp_const m)
  have hcenterInt : Integrable (fun x => f x - m) μ :=
    hcenter.integrable (by norm_num)
  have hsq := hcenter.integrable_sq
  have hlin : Integrable (fun x => (2 * (m - c)) * (f x - m)) μ :=
    hcenterInt.const_mul _
  have hpoly : (fun x => (f x - c) ^ 2) =
      (fun x => ((f x - m) ^ 2 + (2 * (m - c)) * (f x - m)) +
        (m - c) ^ 2) := by
    funext x
    ring
  rw [hpoly]
  rw [integral_add (f := fun x => (f x - m) ^ 2 + (2 * (m - c)) * (f x - m))
    (g := fun _ => (m - c) ^ 2) (hsq.add hlin) (integrable_const _),
    integral_add hsq hlin, integral_const_mul, integral_const]
  have hzero : (∫ x, f x - m ∂μ) = 0 := integral_sub_average μ f
  rw [hzero]
  simp only [mul_zero, add_zero, smul_eq_mul]
  rfl

/-- Comparing to any scalar bounds the genuine quadratic mean oscillation. -/
theorem integral_sq_sub_average_le_const_error
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : MemLp f 2 μ) (c : ℝ) :
    (∫ x, (f x - (⨍ y, f y ∂μ)) ^ 2 ∂μ) ≤
      ∫ x, (f x - c) ^ 2 ∂μ := by
  rw [integral_sq_sub_const_eq_mean_error μ f hf c]
  exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))

/-- An actual comparison function transfers quadratic mean oscillation with
the actual squared comparison error. No desired decay or mean bound is an input. -/
theorem integral_sq_mean_oscillation_le_comparison_error
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (u v : α → ℝ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, (u x - (⨍ y, u y ∂μ)) ^ 2 ∂μ) ≤
      2 * (∫ x, (u x - v x) ^ 2 ∂μ) +
        2 * (∫ x, (v x - (⨍ y, v y ∂μ)) ^ 2 ∂μ) := by
  let m : ℝ := ⨍ y, v y ∂μ
  have herror : Integrable (fun x => (u x - v x) ^ 2) μ :=
    (hu.sub hv).integrable_sq
  have hvcenter : Integrable (fun x => (v x - m) ^ 2) μ :=
    (hv.sub (memLp_const m)).integrable_sq
  have huconst : Integrable (fun x => (u x - m) ^ 2) μ :=
    (hu.sub (memLp_const m)).integrable_sq
  calc
    _ ≤ ∫ x, (u x - m) ^ 2 ∂μ :=
      integral_sq_sub_average_le_const_error μ u hu m
    _ ≤ ∫ x, 2 * (u x - v x) ^ 2 + 2 * (v x - m) ^ 2 ∂μ := by
      apply integral_mono huconst ((herror.const_mul 2).add (hvcenter.const_mul 2))
      intro x
      change (u x - m) ^ 2 ≤ 2 * (u x - v x) ^ 2 + 2 * (v x - m) ^ 2
      nlinarith only [sq_nonneg ((u x - v x) - (v x - m))]
    _ = _ := by
      rw [integral_add (herror.const_mul 2) (hvcenter.const_mul 2),
        integral_const_mul, integral_const_mul]

end MathLeanDirichletHeatKernelBounds.Internal
