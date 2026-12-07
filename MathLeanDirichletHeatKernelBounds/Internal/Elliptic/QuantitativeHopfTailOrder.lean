/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfTailOrder
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A separated positive donor gives an explicit lower budget for the
actual ordinary time-L¹ tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A positive height on a separated ball over a positive-measure past
window gives the displayed lower bound for the actual ordinary time-L¹ tail.
The distance upper bound makes the estimate uniform in the donor geometry. -/
theorem ordinary_tail_time_lower_bound_of_ae_lower_on_ball
    {d : ℕ} {s R a c M : ℝ} (hs : 0 < s) (hR : 0 < R)
    (ha : 0 < a) (hc : 0 < c) (hM : 0 < M)
    (x₀ y₀ : Space d) {I J : Set ℝ} (hJI : J ⊆ I)
    (_hJ : 0 < (volume : Measure ℝ) J)
    (hSep : ball y₀ a ⊆ (ball x₀ R)ᶜ)
    (hDistance : dist y₀ x₀ + a ≤ M)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hHeight : ∀ᵐ z ∂volume.restrict (J ×ˢ ball y₀ a), c ≤ u z) :
    ENNReal.ofReal (R ^ (2 * s)) *
        (ENNReal.ofReal (c / M ^ ((d : ℝ) + 2 * s)) * volume (ball y₀ a)) *
        volume J ≤ tailTimeNorm 1 I s R x₀ u := by
  let k := c / M ^ ((d : ℝ) + 2 * s)
  have hk : 0 < k := div_pos hc (Real.rpow_pos_of_pos hM _)
  let L := ENNReal.ofReal (R ^ (2 * s)) *
    (ENNReal.ofReal k * volume (ball y₀ a))
  have hL : 0 < L := by
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hk).ne'
        (measure_ball_pos volume y₀ ha).ne').ne'
  have hTail : ∀ᵐ t ∂volume.restrict J, L ≤ tail s R x₀ u t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hHeight] with t ht
    unfold tail
    refine mul_le_mul' le_rfl ?_
    calc
      ENNReal.ofReal k * volume (ball y₀ a) =
          ∫⁻ _ in ball y₀ a, ENNReal.ofReal k := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in ball y₀ a,
          ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
        apply lintegral_mono_ae
        filter_upwards [ht, ae_restrict_mem measurableSet_ball] with y hy hyB
        have hyD : R ≤ dist y x₀ := le_of_not_gt (hSep hyB)
        have hNorm : ‖y - x₀‖ ≤ M := by
          rw [← dist_eq_norm]
          calc
            dist y x₀ ≤ dist y y₀ + dist y₀ x₀ := dist_triangle y y₀ x₀
            _ ≤ M := by
              nlinarith [mem_ball.mp hyB, hDistance]
        have hPos : 0 < ‖y - x₀‖ := by
          rw [← dist_eq_norm]
          exact hR.trans_le hyD
        have hP : 0 < ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
          Real.rpow_pos_of_pos hPos _
        have hPower := Real.rpow_le_rpow hPos.le hNorm
          (by positivity : 0 ≤ (d : ℝ) + 2 * s)
        apply ENNReal.ofReal_le_ofReal
        exact (div_le_div_of_nonneg_left hc.le hP hPower).trans
          (div_le_div_of_nonneg_right (hy.trans (le_abs_self _)) hP.le)
      _ ≤ _ := lintegral_mono_set hSep
  unfold tailTimeNorm
  rw [eLpNorm_one_eq_lintegral_eNorm
    (aeStronglyMeasurable_ordinary_tail_on_window s R x₀ I u hu)]
  simp only [eNorm_eq_self]
  have h : L * (volume : Measure ℝ) J ≤
      ∫⁻ t in J, tail s R x₀ u t := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    exact lintegral_mono_ae hTail
  exact h.trans (lintegral_mono_set hJI)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
