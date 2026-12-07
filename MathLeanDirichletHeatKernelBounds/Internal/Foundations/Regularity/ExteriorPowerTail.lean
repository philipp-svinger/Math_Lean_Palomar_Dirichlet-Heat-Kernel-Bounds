/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative ordinary tails under a pointwise power on the full exterior. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

/-- Exterior growth of order `κ < 2s` controls the ordinary tail at radius
`r` by the growth coefficient times `r^κ`. -/
theorem tail_le_of_exterior_power_exists {d : ℕ} (hd : 0 < d) {s κ : ℝ}
    (hκ : κ < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ) (x : Space d) (r A : ℝ),
      0 < r → 0 ≤ A →
      (∀ y ∉ ball x r, |u y| ≤ A * ‖y - x‖ ^ κ) →
      tail s r x (fun z => u z.2) 0 ≤ ENNReal.ofReal (C * A * r ^ κ) := by
  let p : ℝ := κ - ((d : ℝ) + 2 * s)
  let V : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1)
  let C := V / (2 * s - κ)
  have hC : 0 < C := div_pos
    (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd)) (sub_pos.mpr hκ)
  have hp : p < -(d : ℝ) := by dsimp [p]; linarith
  refine ⟨C, hC, ?_⟩
  intro u x r A hr hA hPower
  have hpoint : ∀ᵐ y ∂volume.restrict (ball x r)ᶜ,
      ENNReal.ofReal (|u y| / ‖y - x‖ ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal A * ENNReal.ofReal (‖y - x‖ ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hyx : y ≠ x := fun h => hy (h ▸ mem_ball_self hr)
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    rw [← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [p]
    rw [Real.rpow_sub hpos, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hPower y hy) (Real.rpow_nonneg hpos.le _)
  have hInt := lintegral_mono_ae hpoint
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_norm_rpow_compl_ball hd hp x hr] at hInt
  unfold tail
  apply (mul_le_mul' (le_refl _) hInt).trans_eq
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  congr 1
  have he₁ : (d : ℝ) + p = κ - 2 * s := by dsimp [p]; ring
  have he₂ : -(d : ℝ) - p = 2 * s - κ := by dsimp [p]; ring
  rw [he₁, he₂]
  calc
    _ = C * A * (r ^ (2 * s) * r ^ (κ - 2 * s)) := by dsimp only [C, V]; ring
    _ = _ := by rw [← Real.rpow_add hr, show 2 * s + (κ - 2 * s) = κ by ring]

end MathLeanDirichletHeatKernelBounds.Internal
