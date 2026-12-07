/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The boundary distance of the half-space in normal coordinates. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set

/-- The distance to the exterior of an open half-space is the positive
part of its unit normal coordinate. -/
theorem boundaryDistance_open_halfspace {d : ℕ} (ν : Space d) (hν : ‖ν‖ = 1)
    (x : Space d) : boundaryDistance {y | 0 < inner ℝ y ν} x = max (inner ℝ x ν) 0 := by
  let H : Set (Space d) := {y | 0 < inner ℝ y ν}
  let t := inner ℝ x ν
  change boundaryDistance H x = max t 0
  by_cases hx : 0 < t
  · rw [max_eq_left hx.le]
    let z : Space d := x - t • ν
    have hz : z ∈ Hᶜ := by
      change ¬ 0 < inner ℝ (x - t • ν) ν
      rw [inner_sub_left, real_inner_smul_left]
      have hνν : inner ℝ ν ν = 1 := by simp [hν]
      rw [hνν, mul_one]
      change ¬ 0 < t - t
      simp only [sub_self, lt_irrefl, not_false_eq_true]
    have hUpper : boundaryDistance H x ≤ t := by
      apply (infDist_le_dist_of_mem hz).trans_eq
      rw [dist_eq_norm, show x - z = t • ν by dsimp only [z]; abel,
        norm_smul, hν, Real.norm_eq_abs, abs_of_pos hx, mul_one]
    have hLower : t ≤ boundaryDistance H x := by
      change t ≤ infDist x Hᶜ
      apply (le_infDist ⟨z, hz⟩).2
      intro y hy
      have hy' : inner ℝ y ν ≤ 0 := le_of_not_gt hy
      have h := abs_real_inner_le_norm (x - y) ν
      rw [inner_sub_left, hν, mul_one, ← dist_eq_norm] at h
      have hSub : t ≤ inner ℝ x ν - inner ℝ y ν := by
        simpa only [sub_zero] using sub_le_sub_left hy' t
      exact hSub.trans ((le_abs_self _).trans h)
    exact le_antisymm hUpper hLower
  · have hx' : x ∈ Hᶜ := hx
    rw [boundaryDistance_zero_of_compl hx', max_eq_right (le_of_not_gt hx)]

end MathLeanDirichletHeatKernelBounds.Internal
