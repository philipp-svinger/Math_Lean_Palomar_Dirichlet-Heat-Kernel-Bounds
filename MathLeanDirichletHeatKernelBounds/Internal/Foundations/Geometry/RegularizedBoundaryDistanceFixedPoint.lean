/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The averaging fixed point in the regularized boundary-distance construction. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped NNReal

/-- Average the boundary distance at the trial radius divided by two. -/
def averagedBoundaryDistance {d : ℕ} (Ω : Set (Space d)) (μ : Measure (Space d))
    (x : Space d) (t : ℝ) : ℝ :=
  ∫ z, boundaryDistance Ω (x - (t / 2) • z) ∂μ

private theorem averagedBoundaryDistance_integrable
    {d : ℕ} (Ω : Set (Space d)) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (x : Space d) (t : ℝ) :
    Integrable (fun z => boundaryDistance Ω (x - (t / 2) • z)) μ := by
  have hD : Continuous (boundaryDistance Ω) := continuous_infDist_pt Ωᶜ
  have hScale : Continuous (fun z : Space d => (t / 2) • z) :=
    (continuous_id : Continuous (fun z : Space d => z)).const_smul (t / 2)
  have hCont : Continuous (fun z => boundaryDistance Ω (x - (t / 2) • z)) :=
    hD.comp (continuous_const.sub hScale)
  apply Integrable.mono' (integrable_const (boundaryDistance Ω x + |t / 2|))
    hCont.aestronglyMeasurable
  filter_upwards [hμ] with z hz
  have hDist : dist (x - (t / 2) • z) x = |t / 2| * ‖z‖ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  rw [Real.norm_eq_abs, abs_of_nonneg (boundaryDistance_nonneg Ω _)]
  exact (boundaryDistance_le_add_dist Ω _ x).trans
    (add_le_add le_rfl (hDist.trans_le (mul_le_of_le_one_right (abs_nonneg _) hz)))

/-- The averaged distance has contraction constant one half in its trial
radius and Lipschitz constant one in its spatial center. -/
theorem averagedBoundaryDistance_abs_sub_le
    {d : ℕ} (Ω : Set (Space d)) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) (x y : Space d) (t u : ℝ) :
    |averagedBoundaryDistance Ω μ x t - averagedBoundaryDistance Ω μ y u| ≤
      dist x y + |t - u| / 2 := by
  have hX := averagedBoundaryDistance_integrable Ω μ hμ x t
  have hY := averagedBoundaryDistance_integrable Ω μ hμ y u
  have hBound : ∀ᵐ z ∂μ,
      ‖boundaryDistance Ω (x - (t / 2) • z) -
        boundaryDistance Ω (y - (u / 2) • z)‖ ≤ dist x y + |t - u| / 2 := by
    filter_upwards [hμ] with z hz
    have hSpace : dist (x - (t / 2) • z) (y - (t / 2) • z) = dist x y := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
    have hTime : dist (y - (t / 2) • z) (y - (u / 2) • z) ≤ |t - u| / 2 := by
      rw [dist_eq_norm, sub_sub_sub_cancel_left, ← sub_smul,
        show u / 2 - t / 2 = (u - t) / 2 by ring, norm_smul, Real.norm_eq_abs,
        abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm u t]
      exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (by norm_num)) hz
    rw [Real.norm_eq_abs]
    exact (boundaryDistance_lipschitz Ω _ _).trans
      ((dist_triangle _ (y - (t / 2) • z) _).trans (add_le_add hSpace.le hTime))
  unfold averagedBoundaryDistance
  rw [← integral_sub hX hY, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const hBound).trans_eq (by simp [measureReal_def])

/-- The scalar fixed point of the regularized-distance averaging formula.
It is nonnegative and globally Lipschitz, and the unnormalized fixed
point lies between two thirds and twice the ordinary boundary distance. -/
theorem exists_averaged_boundaryDistance_fixedPoint
    {d : ℕ} (Ω : Set (Space d)) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) :
    ∃ δ : Space d → ℝ, LipschitzWith 2 δ ∧
      (∀ x, δ x = averagedBoundaryDistance Ω μ x (δ x)) ∧
      (∀ x t, t = averagedBoundaryDistance Ω μ x t → t = δ x) ∧
      ∀ x, (2 / 3) * boundaryDistance Ω x ≤ δ x ∧ δ x ≤ 2 * boundaryDistance Ω x := by
  let F (x : Space d) := averagedBoundaryDistance Ω μ x
  have hHalf : ((↑(1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
  have hContract (x : Space d) : ContractingWith (1 / 2 : ℝ≥0) (F x) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro t u
    simp only [Real.dist_eq, hHalf]
    have h := averagedBoundaryDistance_abs_sub_le Ω μ hμ x x t u
    simp only [dist_self, zero_add] at h
    exact h.trans_eq (by ring)
  let δ (x : Space d) := ContractingWith.fixedPoint (F x) (hContract x)
  have hFixed (x : Space d) : F x (δ x) = δ x := (hContract x).fixedPoint_isFixedPt.eq
  refine ⟨δ, LipschitzWith.of_dist_le_mul ?_, fun x => (hFixed x).symm,
    fun x t ht => (hContract x).fixedPoint_unique ht.symm, ?_⟩
  · intro x y
    have hD := (hContract x).dist_fixedPoint_fixedPoint_of_dist_le' (F y)
      (hContract x).fixedPoint_isFixedPt (hContract y).fixedPoint_isFixedPt (C := dist x y)
      (fun t => by
        rw [Real.dist_eq]
        simpa only [F, sub_self, abs_zero, zero_div, add_zero]
          using averagedBoundaryDistance_abs_sub_le Ω μ hμ x y t t)
    have hFactor : dist x y / (1 - (↑(1 / 2 : ℝ≥0) : ℝ)) = 2 * dist x y := by
      rw [hHalf]
      ring
    exact hD.trans_eq hFactor
  · intro x
    have h₀ : F x 0 = boundaryDistance Ω x := by
      simp [F, averagedBoundaryDistance, measureReal_def]
    have hNonneg : 0 ≤ δ x := by
      rw [← hFixed x]
      exact integral_nonneg fun z => boundaryDistance_nonneg Ω _
    have hDiff := averagedBoundaryDistance_abs_sub_le Ω μ hμ x x (δ x) 0
    change |F x (δ x) - F x 0| ≤ _ at hDiff
    rw [hFixed x, h₀, dist_self, zero_add, sub_zero, abs_of_nonneg hNonneg] at hDiff
    exact ⟨by linarith only [(abs_le.mp hDiff).1],
      by linarith only [(abs_le.mp hDiff).2]⟩

end MathLeanDirichletHeatKernelBounds.Internal
