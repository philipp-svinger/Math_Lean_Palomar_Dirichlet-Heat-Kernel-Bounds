/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition

/-! Bound the exact modified-tail annuli by their outer ball masses. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

/-- The modified tail at the inner radius is controlled by the original
outer tail and the actual unnormalized masses in the intermediate balls. -/
theorem modifiedTail_le_geometric_ball_masses
    {d : ℕ} (hd : 0 < d) {s σ r θ : ℝ} (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < s)
    (hr : 0 < r) (hθ : 1 < θ)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    (N : ℕ) (u : SpaceTime d → ℝ) (t : ℝ) :
    let R := θ ^ N * r
    let a := 2 * s - σ
    let p := (d : ℝ) + a
    modifiedTail s σ B r x₀ u t ≤
      (∑ j ∈ Finset.range N, ENNReal.ofReal (r ^ a * (θ ^ j * r) ^ (-p)) *
        ∫⁻ y in ball x₀ (θ ^ (j + 1) * r), ENNReal.ofReal |u (t, y)|) +
        ENNReal.ofReal ((r / R) ^ a) * modifiedTail s σ B R x₀ u t := by
  intro R a p
  have hR : 0 < R := mul_pos (pow_pos (zero_lt_one.trans hθ) _) hr
  have hRatio : (r / R) ^ a * R ^ a = r ^ a := by
    rw [Real.div_rpow hr.le hR.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']
  have hFar : ENNReal.ofReal (r ^ a) *
      (∫⁻ y in B \ ball x₀ R, ENNReal.ofReal (|u (t, y)| *
        ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))) =
        ENNReal.ofReal ((r / R) ^ a) * modifiedTail s σ B R x₀ u t := by
    rw [modifiedTail, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hr.le hR.le) _), hRatio]
  rw [modifiedTail_eq_geometric_shells s σ B hB x₀ hr.le hθ.le N u t,
    Finset.mul_sum, hFar]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j _
    have hShell := modifiedTailShellIntegral_le_average hd s σ hs hσ hσs B hB x₀ hr hθ j u t
    have hVol := tailShellAverage_mul_volume hd x₀ hr hθ j u t
    have hMass : modifiedTailShellIntegral s σ B x₀ r θ j u t ≤
        ENNReal.ofReal ((θ ^ j * r) ^ (-p)) *
          (∫⁻ y in ball x₀ (θ ^ (j + 1) * r), ENNReal.ofReal |u (t, y)|) := by
      change modifiedTailShellIntegral s σ B x₀ r θ j u t ≤
        ENNReal.ofReal ((θ ^ j * r) ^ (-p)) *
          (volume (tailShell x₀ r θ j)) * tailShellAverage x₀ r θ j u t at hShell
      rw [mul_assoc, mul_comm (volume (tailShell x₀ r θ j)), hVol] at hShell
      exact hShell.trans (mul_le_mul_of_nonneg_left
        (lintegral_mono_set (sdiff_subset : tailShell x₀ r θ j ⊆ ball x₀ (θ ^ (j + 1) * r))) bot_le)
    refine (mul_le_mul_of_nonneg_left hMass bot_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  · exact le_rfl

end MathLeanDirichletHeatKernelBounds.Internal
