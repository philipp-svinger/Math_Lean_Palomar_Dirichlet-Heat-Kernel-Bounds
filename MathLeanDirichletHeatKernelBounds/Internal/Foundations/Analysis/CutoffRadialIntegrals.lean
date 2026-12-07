/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.RadialIntegrals

open MeasureTheory Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- Exact near cutoff input, finite for all `0 < s < 1`. -/
theorem cutoff_near_integral (hd : 0 < d) {s : ℝ} (hs : 0 < s ∧ s < 1)
    (x : Space d) {R : ℝ} (hR : 0 < R) :
    (∫ y : Space d in ball x R, ‖y - x‖ ^ (2 - (d : ℝ) - 2 * s)) =
      ((d : ℝ) * (volume : MeasureTheory.Measure (Space d)).real (ball 0 1) /
        (2 - 2 * s)) * R ^ (2 - 2 * s) := by
  have ha : -(d : ℝ) < 2 - (d : ℝ) - 2 * s := by linarith [hs.2]
  rw [integral_norm_rpow_ball hd ha x hR]
  have he : (d : ℝ) + (2 - (d : ℝ) - 2 * s) = 2 - 2 * s := by ring
  rw [he]
  ring

/-- Exact far cutoff input, finite for all `0 < s < 1`. -/
theorem cutoff_far_integral (hd : 0 < d) {s : ℝ} (hs : 0 < s ∧ s < 1)
    (x : Space d) {R : ℝ} (hR : 0 < R) :
    (∫ y : Space d in (ball x R)ᶜ, ‖y - x‖ ^ (-(d : ℝ) - 2 * s)) =
      ((d : ℝ) * (volume : MeasureTheory.Measure (Space d)).real (ball 0 1) /
        (2 * s)) * R ^ (-2 * s) := by
  have ha : -(d : ℝ) - 2 * s < -(d : ℝ) := by linarith [hs.1]
  rw [integral_norm_rpow_compl_ball hd ha x hR]
  have he : (d : ℝ) + (-(d : ℝ) - 2 * s) = -2 * s := by ring
  have hb : -(d : ℝ) - (-(d : ℝ) - 2 * s) = 2 * s := by ring
  rw [he, hb]
  ring

/-- The near ENNReal integral has the same finite cutoff scale. -/
theorem cutoff_near_lintegral (hd : 0 < d) {s : ℝ} (hs : 0 < s ∧ s < 1)
    (x : Space d) {R : ℝ} (hR : 0 < R) :
    (∫⁻ y : Space d in ball x R,
      ENNReal.ofReal (‖y - x‖ ^ (2 - (d : ℝ) - 2 * s))) =
      ENNReal.ofReal (((d : ℝ) *
        (volume : MeasureTheory.Measure (Space d)).real (ball 0 1) /
        (2 - 2 * s)) * R ^ (2 - 2 * s)) := by
  have ha : -(d : ℝ) < 2 - (d : ℝ) - 2 * s := by linarith [hs.2]
  rw [lintegral_norm_rpow_ball hd ha x hR]
  congr 1
  have he : (d : ℝ) + (2 - (d : ℝ) - 2 * s) = 2 - 2 * s := by ring
  rw [he]
  ring

/-- The far ENNReal integral has the same finite cutoff scale. -/
theorem cutoff_far_lintegral (hd : 0 < d) {s : ℝ} (hs : 0 < s ∧ s < 1)
    (x : Space d) {R : ℝ} (hR : 0 < R) :
    (∫⁻ y : Space d in (ball x R)ᶜ,
      ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s))) =
      ENNReal.ofReal (((d : ℝ) *
        (volume : MeasureTheory.Measure (Space d)).real (ball 0 1) /
        (2 * s)) * R ^ (-2 * s)) := by
  have ha : -(d : ℝ) - 2 * s < -(d : ℝ) := by linarith [hs.1]
  rw [lintegral_norm_rpow_compl_ball hd ha x hR]
  congr 1
  have he : (d : ℝ) + (-(d : ℝ) - 2 * s) = -2 * s := by ring
  have hb : -(d : ℝ) - (-(d : ℝ) - 2 * s) = 2 * s := by ring
  rw [he, hb]
  ring

/-- Both cutoff estimates use positive constants fixed before the center and radius. -/
theorem cutoff_radial_bounds (hd : 0 < d) {s : ℝ} (hs : 0 < s ∧ s < 1) :
    ∃ Cnear Cfar : ℝ, 0 < Cnear ∧ 0 < Cfar ∧
      ∀ (x : Space d) (R : ℝ), 0 < R →
        IntegrableOn (fun y : Space d => ‖y - x‖ ^ (2 - (d : ℝ) - 2 * s))
          (ball x R) volume ∧
        (∫ y : Space d in ball x R, ‖y - x‖ ^ (2 - (d : ℝ) - 2 * s)) ≤
          Cnear * R ^ (2 - 2 * s) ∧
        IntegrableOn (fun y : Space d => ‖y - x‖ ^ (-(d : ℝ) - 2 * s))
          (ball x R)ᶜ volume ∧
        (∫ y : Space d in (ball x R)ᶜ, ‖y - x‖ ^ (-(d : ℝ) - 2 * s)) ≤
          Cfar * R ^ (-2 * s) := by
  have haN : -(d : ℝ) < 2 - (d : ℝ) - 2 * s := by linarith [hs.2]
  have haF : -(d : ℝ) - 2 * s < -(d : ℝ) := by linarith [hs.1]
  obtain ⟨Cnear, hCn, hnear⟩ := integral_norm_rpow_ball_bound hd haN
  obtain ⟨Cfar, hCf, hfar⟩ := integral_norm_rpow_compl_ball_bound hd haF
  refine ⟨Cnear, Cfar, hCn, hCf, ?_⟩
  intro x R hR
  obtain ⟨hin, hbN⟩ := hnear x R hR
  obtain ⟨hout, hbF⟩ := hfar x R hR
  have heN : (d : ℝ) + (2 - (d : ℝ) - 2 * s) = 2 - 2 * s := by ring
  have heF : (d : ℝ) + (-(d : ℝ) - 2 * s) = -2 * s := by ring
  exact ⟨hin, by simpa only [heN] using hbN,
    hout, by simpa only [heF] using hbF⟩

end MathLeanDirichletHeatKernelBounds.Internal.RadialIntegrals
