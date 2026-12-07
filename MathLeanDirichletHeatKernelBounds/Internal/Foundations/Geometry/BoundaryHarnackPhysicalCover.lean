/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import Mathlib.Tactic.Linarith

/-! Fitted physical quotient caps at all faces of the closed half patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set

/-- Each point of the closed half cylinder has a relative neighborhood
controlled on a small backward cylinder whose entire parent fits the
enlarged cylinder. A terminal-time neighborhood is open in the ambient
space even though its backward cylinder ends at time zero. -/
theorem boundary_harnack_fitted_physical_cover_exists
    {d : ℕ} {s η θ a : ℝ} (hs : 0 < s) (hη : 0 < η) (hηθ : η < θ)
    (ha : 0 < a) (Ω : Set (Space d)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ z ∈ closure (cylinder s Ω η),
        ∃ (t₀ : ℝ) (W : Set (SpaceTime d)), IsOpen W ∧ z ∈ W ∧
          centeredCylinder s (univ : Set (Space d)) t₀ z.2 R ⊆ cylinder s univ θ ∧
          cylinder s Ω η ∩ W ⊆ centeredCylinder s Ω t₀ z.2 (R * a) := by
  have hs₂ : 0 < 2 * s := by positivity
  let h := θ ^ (2 * s) - η ^ (2 * s)
  have hh : 0 < h := sub_pos.mpr (Real.rpow_lt_rpow hη.le hηθ hs₂)
  let R₀ := min ((θ - η) / 2) (h ^ (2 * s)⁻¹)
  have hR₀ : 0 < R₀ := lt_min (half_pos (sub_pos.mpr hηθ)) (Real.rpow_pos_of_pos hh _)
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR hRR z hz
  have hRspace : R ≤ (θ - η) / 2 := hRR.trans (min_le_left _ _)
  have hRtime : R ^ (2 * s) ≤ h := (Real.rpow_le_rpow hR.le
    (hRR.trans (min_le_right _ _)) hs₂.le).trans_eq (Real.rpow_inv_rpow hh.le hs₂.ne')
  have hGeom : closure (cylinder s Ω η) ⊆
      Icc (-(η ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) η :=
    closure_minimal
      (Set.prod_mono Ioo_subset_Icc_self (inter_subset_right.trans ball_subset_closedBall))
      (isClosed_Icc.prod isClosed_closedBall)
  have hzt : z.1 ∈ Icc (-(η ^ (2 * s))) 0 := (hGeom hz).1
  have hzx := mem_closedBall.mp (hGeom hz).2
  let e := (R * a) ^ (2 * s)
  have he : 0 < e := Real.rpow_pos_of_pos (mul_pos hR ha) _
  let t₀ := min 0 (z.1 + e / 2)
  let T := if t₀ = 0 then (1 : ℝ) else t₀
  have hzt₀ : z.1 ≤ t₀ := le_min hzt.2 (by linarith only [he])
  have ht₀ : t₀ ≤ 0 := min_le_left _ _
  have hPast : t₀ - e < z.1 := by
    have hMin := min_le_right (0 : ℝ) (z.1 + e / 2)
    linarith only [hMin, he]
  have hFuture : z.1 < T := by
    by_cases hZero : t₀ = 0
    · simpa only [T, hZero, ite_true] using hzt.2.trans_lt zero_lt_one
    · have hNegative : z.1 + e / 2 < 0 := by
        by_contra! hn
        exact hZero (min_eq_left hn)
      dsimp only [T]
      rw [ite_eq_right hZero, show t₀ = z.1 + e / 2 from min_eq_right hNegative.le]
      linarith only [he]
  let W := Ioo (t₀ - e) T ×ˢ ball z.2 (R * a)
  refine ⟨t₀, W, isOpen_Ioo.prod isOpen_ball,
    ⟨⟨hPast, hFuture⟩, mem_ball_self (mul_pos hR ha)⟩, ?_, ?_⟩
  · apply Set.prod_mono
    · exact Ioo_subset_Ioo (by dsimp only [h] at hRtime; linarith only [hzt.1, hzt₀, hRtime]) ht₀
    · apply inter_subset_inter_right
      intro y hy
      exact mem_ball.mpr ((dist_triangle y z.2 0).trans_lt
        (by linarith only [mem_ball.mp hy, hzx, hRspace, hηθ]))
  · intro w hw
    have hTop : w.1 < t₀ := by
      by_cases hZero : t₀ = 0
      · rw [hZero]
        exact hw.1.1.2
      · have ht : w.1 < T := hw.2.1.2
        simpa only [T, hZero, ite_false] using ht
    exact ⟨⟨hw.2.1.1, hTop⟩, hw.1.2.1, hw.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal

end
