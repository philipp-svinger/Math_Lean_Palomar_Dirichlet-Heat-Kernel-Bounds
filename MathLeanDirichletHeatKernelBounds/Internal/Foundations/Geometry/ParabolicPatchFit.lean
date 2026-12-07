/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders

/-! Uniform room for the centered cylinders on a smaller original patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set

/-- One radius fits all backward cylinders centered on the smaller origin
cylinder into the larger origin cylinder, on both physical factors. -/
theorem centered_cylinders_fit_inside_origin_patch_exists
    {d : ℕ} {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b) :
    ∃ R : ℝ, 0 < R ∧ ∀ (t : ℝ) (x : Space d),
      (t, x) ∈ cylinder s univ a → ∀ r : ℝ, 0 < r → r ≤ R →
        backwardInterval s t r ⊆ backwardInterval s 0 b ∧ ball x r ⊆ ball 0 b := by
  let L := (b ^ (2 * s) - a ^ (2 * s)) / 2
  have hs₂ : 0 < 2 * s := by positivity
  have hL : 0 < L := half_pos (sub_pos.mpr (Real.rpow_lt_rpow ha.le hab hs₂))
  let R := min ((b - a) / 2) (L ^ (2 * s)⁻¹)
  have hR : 0 < R := lt_min (half_pos (sub_pos.mpr hab)) (Real.rpow_pos_of_pos hL _)
  refine ⟨R, hR, ?_⟩
  intro t x hx r hr hrR
  have hT : r ^ (2 * s) ≤ L := (Real.rpow_le_rpow hr.le
    (hrR.trans (min_le_right _ _)) hs₂.le).trans_eq (Real.rpow_inv_rpow hL.le hs₂.ne')
  have hxT : t ∈ Ioo (-(a ^ (2 * s))) 0 := hx.1
  have hSpace : r ≤ (b - a) / 2 := hrR.trans (min_le_left _ _)
  refine ⟨?_, ?_⟩
  · apply backwardInterval_subset _ hxT.2.le
    dsimp only [L] at hT
    have hLt := (sub_pos.mpr (Real.rpow_lt_rpow ha.le hab hs₂)).le
    linarith only [hxT.1, hT, hLt]
  · intro y hy
    have hxy := mem_ball.mp hy
    have hx₀ := mem_ball.mp hx.2.2
    exact mem_ball.mpr ((dist_triangle y x 0).trans_lt (by linarith only [hxy, hx₀, hSpace, hab]))

end MathLeanDirichletHeatKernelBounds.Internal

end
