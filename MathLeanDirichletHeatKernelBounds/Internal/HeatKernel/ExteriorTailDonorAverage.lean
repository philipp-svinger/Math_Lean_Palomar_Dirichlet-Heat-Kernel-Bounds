/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ExteriorTailCenterComparison
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Averaging positive Harnack strip estimates over a nearby donor ball. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set

/-- Positive strip estimates at all centers in a donor ball control the common
exterior integral by the average of their right-hand sides on that ball. -/
theorem positive_exterior_strip_le_donor_ball_integral {d : ℕ}
    {m e r ρ c : ℝ} (hm : 0 ≤ m) (hr : 0 < r) (hρ : 0 < ρ) (hroom : r + ρ ≤ e)
    (y : Space d) (J : Set ℝ) (hJ : MeasurableSet J) (w : SpaceTime d → ℝ)
    (hw : ∀ t ∈ J, ∀ x, 0 ≤ w (t, x))
    (H : Space d → ℝ) (hH : IntegrableOn H (ball y ρ))
    (hstrip : ∀ z ∈ ball y ρ,
      let B := J ×ˢ (ball z r)ᶜ
      IntegrableOn (fun p : SpaceTime d => w p / ‖p.2 - z‖ ^ m) B ∧
        (∫ p : SpaceTime d in B, w p / ‖p.2 - z‖ ^ m) ≤ c * H z) :
    let A := J ×ˢ (ball y e)ᶜ
    IntegrableOn (fun p : SpaceTime d => w p / ‖p.2 - y‖ ^ m) A ∧
      volume.real (ball y ρ) * (∫ p : SpaceTime d in A, w p / ‖p.2 - y‖ ^ m) ≤
        ((2 : ℝ) ^ m * c) * ∫ z in ball y ρ, H z := by
  intro A
  let I := ∫ p : SpaceTime d in A, w p / ‖p.2 - y‖ ^ m
  have hcompare (z : Space d) (hz : z ∈ ball y ρ) :=
    positive_exterior_strip_integral_le_of_center_dist hm hr y z
      (le_trans (add_le_add le_rfl (show dist y z ≤ ρ by
        rw [dist_comm]; exact (mem_ball.mp hz).le)) hroom) J hJ w hw (hstrip z hz).1
  refine ⟨(hcompare y (mem_ball_self hρ)).1, ?_⟩
  have hpoint (z : Space d) (hz : z ∈ ball y ρ) : I ≤ ((2 : ℝ) ^ m * c) * H z := by
    rw [mul_assoc]
    exact (hcompare z hz).2.trans (mul_le_mul_of_nonneg_left (hstrip z hz).2
      (Real.rpow_nonneg (by norm_num) _))
  have hconst : IntegrableOn (fun _ : Space d => I) (ball y ρ) :=
    integrableOn_const measure_ball_lt_top.ne
  have h := setIntegral_mono_on hconst (hH.const_mul ((2 : ℝ) ^ m * c))
    measurableSet_ball hpoint
  simpa only [setIntegral_const, smul_eq_mul, integral_const_mul] using h

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
