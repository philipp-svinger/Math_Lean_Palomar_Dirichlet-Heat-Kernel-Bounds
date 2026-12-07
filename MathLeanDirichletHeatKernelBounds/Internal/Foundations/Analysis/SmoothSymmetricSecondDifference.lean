/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform truncated-quadratic bounds for symmetric differences of smooth
compactly supported test functions. -/

@[expose] public section

noncomputable section

open scoped NNReal ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem first_order_remainder_le_of_lipschitz_fderiv
    {f : E → ℝ} (hf : Differentiable ℝ f) {C : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ f)) (x y : E) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (C : ℝ) * ‖y - x‖ ^ 2 := by
  have hder : ∀ z ∈ Metric.closedBall x ‖y - x‖,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (C : ℝ) * ‖y - x‖ := by
    intro z hz
    have hz' : ‖z - x‖ ≤ ‖y - x‖ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hnorm : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (C : ℝ) * ‖z - x‖ := by
      simpa only [dist_eq_norm] using hC.dist_le_mul z x
    exact hnorm.trans (mul_le_mul_of_nonneg_left hz' C.coe_nonneg)
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le'
    (x := x) (y := y) (fun z _ => hf z) hder
    (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp only [Metric.mem_closedBall, dist_eq_norm, le_refl])
  simpa only [pow_two, mul_assoc] using h

private theorem symmetric_second_difference_le_of_lipschitz_fderiv
    {f : E → ℝ} (hf : Differentiable ℝ f) {C : ℝ≥0}
    (hC : LipschitzWith C (fderiv ℝ f)) (x h : E) :
    |2 * f x - f (x + h) - f (x - h)| ≤ 2 * (C : ℝ) * ‖h‖ ^ 2 := by
  have hp := first_order_remainder_le_of_lipschitz_fderiv hf hC x (x + h)
  have hm := first_order_remainder_le_of_lipschitz_fderiv hf hC x (x - h)
  have hsub : x - h - x = -h := by abel
  simp only [add_sub_cancel_left] at hp
  simp only [hsub, map_neg, norm_neg, sub_neg_eq_add] at hm
  have heq : 2 * f x - f (x + h) - f (x - h) =
      -((f (x + h) - f x - fderiv ℝ f x h) +
        (f (x - h) - f x + fderiv ℝ f x h)) := by ring
  rw [← Real.norm_eq_abs, heq, norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

/-- A smooth compactly supported test has a single uniform bound by
`min 1 ‖h‖²` for its symmetric second difference, at every base point and
increment. The bound is produced from compact support of the function and
its second derivative. -/
theorem smooth_compact_symmetric_second_difference_bound
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h,
      |2 * f x - f (x + h) - f (x - h)| ≤ C * min 1 (‖h‖ ^ 2) := by
  obtain ⟨A, hA⟩ := hf.continuous.bounded_above_of_compact_support hc
  have hA0 : 0 ≤ A := (norm_nonneg (f 0)).trans (hA 0)
  have hf' := (contDiff_infty_iff_fderiv.mp hf).2
  have hf'' := (contDiff_infty_iff_fderiv.mp hf').2
  obtain ⟨B, hB⟩ := hf''.continuous.bounded_above_of_compact_support
    ((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hLip : LipschitzWith (⟨B, hB0⟩ : ℝ≥0) (fderiv ℝ f) :=
    lipschitzWith_of_nnNorm_fderiv_le (contDiff_infty_iff_fderiv.mp hf').1
      (fun x => by exact_mod_cast hB x)
  refine ⟨2 * B + 4 * A, by positivity, ?_⟩
  intro x h
  have hquad := symmetric_second_difference_le_of_lipschitz_fderiv
    (contDiff_infty_iff_fderiv.mp hf).1 hLip x h
  have hunif : |2 * f x - f (x + h) - f (x - h)| ≤ 4 * A := by
    have hh := (norm_sub_le (2 * f x - f (x + h)) (f (x - h))).trans
      (add_le_add (norm_sub_le (2 * f x) (f (x + h))) le_rfl)
    simp only [norm_mul, Real.norm_ofNat, Real.norm_eq_abs] at hh
    have ha := hA x
    have hb := hA (x + h)
    have hc' := hA (x - h)
    simp only [Real.norm_eq_abs] at ha hb hc'
    linarith
  by_cases hsmall : ‖h‖ ^ 2 ≤ (1 : ℝ)
  · rw [min_eq_right hsmall]
    exact hquad.trans (mul_le_mul_of_nonneg_right
      (by change 2 * B ≤ 2 * B + 4 * A; linarith) (sq_nonneg _))
  · rw [min_eq_left (le_of_not_ge hsmall), mul_one]
    exact hunif.trans (by linarith)

end MathLeanDirichletHeatKernelBounds.Internal
