/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalPowerOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! The ordinary tail has sharp size at an interior depth radius. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- At a radius comparable to the center depth, the sharp local growth
and the actual fixed outer ordinary tail give a tail of order `r^s`. -/
theorem sharp_boundary_depth_tail_le_exists
    {d : ℕ} (hd : 0 < d) {s L a : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hL₁ : L ≤ 1) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)) (u : SpaceTime d → ℝ) (x₀ : Space d) (t r A T : ℝ),
        0 < r → r ≤ L → 0 ≤ A → 0 ≤ T → boundaryDistance Ω x₀ ≤ a * r →
        (∀ᵐ x ∂volume.restrict (ball x₀ L),
          |u (t, x)| ≤ A * boundaryDistance Ω x ^ s) →
        tail s L x₀ u t ≤ ENNReal.ofReal T →
        tail s r x₀ u t ≤ ENNReal.ofReal (C * (A + T) * r ^ s) := by
  obtain ⟨B, hB, hSplit⟩ := tail_le_of_local_power_and_outer_tail_exists hd
    (show s < 2 * s by linarith only [hs])
  let C := B * (1 + a) ^ s + L ^ (-(2 * s))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω u x₀ t r A T hr hrL hA hT hDepth hGrowth hTail
  let E := (ball x₀ r)ᶜ ∩ ball x₀ L
  have hPower : ∀ᵐ x ∂volume.restrict E, |u (t, x)| ≤ (A * (1 + a) ^ s) * ‖x - x₀‖ ^ s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hGrowth,
      ae_restrict_mem (measurableSet_ball.compl.inter measurableSet_ball)] with x hx hxE
    have hDist : r ≤ ‖x - x₀‖ := by
      simpa only [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hxE.1
    have hδ := boundaryDistance_le_add_dist Ω x x₀
    rw [dist_eq_norm] at hδ
    have hA' := hDepth.trans (mul_le_mul_of_nonneg_left hDist ha)
    have hBound : boundaryDistance Ω x ≤ (1 + a) * ‖x - x₀‖ := by
      rw [add_mul, one_mul]
      linarith only [hA', hδ]
    have hS := Real.rpow_le_rpow (boundaryDistance_nonneg _ _) hBound hs.le
    rw [Real.mul_rpow (add_nonneg zero_le_one ha) (norm_nonneg _)] at hS
    exact hx.trans ((mul_le_mul_of_nonneg_left hS hA).trans_eq (by ring))
  have h := hSplit u x₀ t r L (A * (1 + a) ^ s) hr hL hrL (by positivity) hPower
  have hInner : 0 ≤ B * (A * (1 + a) ^ s) * r ^ s := by positivity
  have hRatio : 0 ≤ (r / L) ^ (2 * s) := by positivity
  refine h.trans ((add_le_add le_rfl (mul_le_mul' le_rfl hTail)).trans ?_)
  rw [← ENNReal.ofReal_mul hRatio, ← ENNReal.ofReal_add hInner (mul_nonneg hRatio hT)]
  apply ENNReal.ofReal_le_ofReal
  have hExp : r ^ (2 * s) ≤ r ^ s :=
    Real.rpow_le_rpow_of_exponent_ge hr (hrL.trans hL₁) (by linarith only [hs])
  rw [Real.div_rpow hr.le hL.le, div_eq_mul_inv, ← Real.rpow_neg hL.le (2 * s)]
  calc
    _ ≤ B * (A * (1 + a) ^ s) * r ^ s + r ^ s * L ^ (-(2 * s)) * T :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hExp (Real.rpow_nonneg hL.le _)) hT)
    _ = (B * (1 + a) ^ s * A + L ^ (-(2 * s)) * T) * r ^ s := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
      have h₁ : 0 ≤ B * (1 + a) ^ s :=
        mul_nonneg hB.le (Real.rpow_nonneg (add_nonneg zero_le_one ha) _)
      have h₂ : 0 ≤ L ^ (-(2 * s)) := Real.rpow_nonneg hL.le _
      exact (add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) hA)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₁) hT)).trans_eq
          (mul_add C A T).symm

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
