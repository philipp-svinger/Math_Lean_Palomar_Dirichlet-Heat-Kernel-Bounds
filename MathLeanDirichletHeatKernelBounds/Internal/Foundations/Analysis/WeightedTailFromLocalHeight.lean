/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails

/-! The locally bounded part of a slice and its actual ordinary tail
control the global weighted tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The ordinary tail controls the portion of the global weighted tail
outside the same centered ball. The remaining part costs its volume
times the actual essential height. -/
theorem weightedTailNorm_le_local_height_add_ordinaryTail
    {d : ℕ} {s R M : ℝ} (hs : 0 < s) (hR : 0 < R) (_hM : 0 ≤ M)
    (u : SpaceTime d → ℝ) (t : ℝ)
    (hBound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 R), |u (t, x)| ≤ M) :
    weightedTailNorm s (fun x => u (t, x)) ≤
      ENNReal.ofReal M * volume (ball (0 : Space d) R) +
        ENNReal.ofReal (R ^ (-2 * s)) * tail s R (0 : Space d) u t := by
  let B := ball (0 : Space d) R
  let p := (d : ℝ) + 2 * s
  let F (x : Space d) := ENNReal.ofReal (|u (t, x)| / (1 + ‖x‖) ^ p)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hLocal : (∫⁻ x in B, F x) ≤ ENNReal.ofReal M * volume B := by
    refine (lintegral_mono_ae (g := fun _ : Space d => ENNReal.ofReal M) ?_).trans_eq ?_
    · filter_upwards [hBound] with x hx
      apply ENNReal.ofReal_le_ofReal
      have hDen : 1 ≤ (1 + ‖x‖) ^ p :=
        Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) hp
      exact (div_le_self (abs_nonneg _) hDen).trans hx
    · rw [lintegral_const, Measure.restrict_apply_univ]
  have hFar : (∫⁻ x in Bᶜ, F x) ≤ ENNReal.ofReal (R ^ (-2 * s)) * tail s R (0 : Space d) u t := by
    calc
      _ ≤ ∫⁻ x in Bᶜ, ENNReal.ofReal (|u (t, x)| / ‖x‖ ^ p) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_ball.compl : MeasurableSet Bᶜ)] with x hx
        have hxR : R ≤ ‖x‖ := by
          simpa only [B, mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hx
        apply ENNReal.ofReal_le_ofReal
        exact div_le_div_of_nonneg_left (abs_nonneg _)
          (Real.rpow_pos_of_pos (hR.trans_le hxR) _)
          (Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) hp)
      _ = _ := by
        unfold tail
        simp only [sub_zero]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR]
        rw [show -2 * s + 2 * s = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  change (∫⁻ x, F x) ≤ _
  rw [← lintegral_add_compl F (measurableSet_ball : MeasurableSet B)]
  exact add_le_add hLocal hFar

end MathLeanDirichletHeatKernelBounds.Internal
