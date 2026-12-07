/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform symmetric second differences of a smooth function on a compact convex set. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set
open scoped ContDiff

/-- A compact convex subset of a smooth region has a uniform quadratic
second-difference bound. The linear Taylor terms cancel on symmetric
increments. -/
theorem exists_norm_secondDifference_le_of_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hConvex : Convex ℝ K) (hKU : K ⊆ U)
    (f : E → F) (hf : ContDiffOn ℝ 2 f U) :
    ∃ C : ℝ, 0 < C ∧ ∀ x h : E, x ∈ K → x + h ∈ K → x - h ∈ K →
      ‖f (x + h) + f (x - h) - (f x + f x)‖ ≤ C * ‖h‖ ^ 2 := by
  have hDf : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_num)
  have hDDF : ContinuousOn (fderiv ℝ (fderiv ℝ f)) K :=
    (hDf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hDDF
  let A := max B 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  have hLip (x y : E) (hx : x ∈ K) (hy : y ∈ K) :
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ A * ‖y - x‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hConvex hx hy
    · intro q hq
      exact (hDf.differentiableOn one_ne_zero q (hKU hq)).differentiableAt
        (hU.mem_nhds (hKU hq))
    · exact fun q hq => (hB q hq).trans (le_max_left _ _)
  have hTaylor (x h : E) (hx : x ∈ K) (hy : x + h ∈ K) :
      ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ A * ‖h‖ ^ 2 := by
    let S := K ∩ closedBall x ‖h‖
    have hS : Convex ℝ S := hConvex.inter (convex_closedBall _ _)
    have hxS : x ∈ S := ⟨hx, mem_closedBall_self (norm_nonneg h)⟩
    have hyS : x + h ∈ S := ⟨hy, mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left])⟩
    have hBound (y : E) (hy : y ∈ S) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ A * ‖h‖ := by
      have h := mem_closedBall.mp hy.2
      rw [dist_eq_norm] at h
      exact (hLip x y hx hy.1).trans (mul_le_mul_of_nonneg_left h hA.le)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (f := f) (φ := fderiv ℝ f x) (s := S)
      (fun y hy => (hf.differentiableOn (by norm_num) y (hKU hy.1)).differentiableAt
        (hU.mem_nhds (hKU hy.1))) hBound hS hxS hyS
    rw [add_sub_cancel_left, mul_assoc, ← pow_two] at h
    exact h
  refine ⟨2 * A, by positivity, ?_⟩
  intro x h hx hPlus hMinus
  have hP := hTaylor x h hx hPlus
  have hM := hTaylor x (-h) hx (by simpa only [sub_eq_add_neg] using hMinus)
  rw [← sub_eq_add_neg, map_neg, norm_neg] at hM
  calc
    _ = ‖(f (x + h) - f x - fderiv ℝ f x h) +
        (f (x - h) - f x - -(fderiv ℝ f x h))‖ := by congr 1; abel
    _ ≤ A * ‖h‖ ^ 2 + A * ‖h‖ ^ 2 := (norm_add_le _ _).trans (add_le_add hP hM)
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal
