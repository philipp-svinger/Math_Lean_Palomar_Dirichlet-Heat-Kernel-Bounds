/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailRealIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-! Positivity and scalar normalization of the existing weighted-tail norm. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

/-- A finite weighted-tail norm is positive when its continuous representative
is positive at one point. -/
theorem weightedTailNorm_toReal_pos_of_continuous_pos
    {d : ℕ} (s : ℝ) (u : Space d → ℝ) (hu : Continuous u)
    (hfinite : weightedTailNorm s u < ⊤) (x : Space d) (hx : 0 < u x) :
    0 < (weightedTailNorm s u).toReal := by
  let N : ℝ := (d : ℝ) + 2 * s
  let f : Space d → ℝ := fun y => |u y| / (1 + ‖y‖) ^ N
  have hden : Continuous (fun y : Space d => (1 + ‖y‖) ^ N) := by
    apply (continuous_const.add continuous_norm).rpow_const
    intro y
    left
    change (1 : ℝ) + ‖y‖ ≠ 0
    exact ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖y‖)
  have hfcont : Continuous f := by
    change Continuous (fun y : Space d => |u y| / (1 + ‖y‖) ^ N)
    exact (continuous_abs.comp hu).div₀ hden
      (fun y => ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
  have hfnonneg (y : Space d) : 0 ≤ f y := by
    dsimp [f]
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hfint : Integrable f volume := by
    dsimp [f, N]
    exact integrable_weightedTailIntegrand s u hu.aemeasurable hfinite
  have hfx : 0 < f x := by
    dsimp [f]
    exact div_pos (abs_pos.mpr (ne_of_gt hx))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hintpos : 0 < ∫ y, f y :=
    integral_pos_of_integrable_nonneg_ne_zero hfcont hfint hfnonneg (ne_of_gt hfx)
  rw [weightedTailNorm_toReal_eq_integral s u hu.aemeasurable hfinite]
  simpa only [f, N] using hintpos

/-- Dividing by the actual positive real weighted-tail norm produces a finite
weighted-tail norm whose real value is exactly one. -/
theorem weightedTailNorm_normalize_toReal_eq_one
    {d : ℕ} (s : ℝ) (u : Space d → ℝ) (_hu : AEMeasurable u volume)
    (hfinite : weightedTailNorm s u < ⊤)
    (hpos : 0 < (weightedTailNorm s u).toReal) :
    weightedTailNorm s (fun x => u x / (weightedTailNorm s u).toReal) < ⊤ ∧
      (weightedTailNorm s (fun x => u x / (weightedTailNorm s u).toReal)).toReal = 1 := by
  let a : ℝ := (weightedTailNorm s u).toReal
  have ha : 0 < a := hpos
  have hfun : (fun x : Space d => u x / a) = fun x => a⁻¹ * u x := by
    funext x
    calc
      u x / a = u x * a⁻¹ := by rw [div_eq_mul_inv]
      _ = a⁻¹ * u x := mul_comm _ _
  have hscale :
      weightedTailNorm s (fun x => u x / a) =
        ENNReal.ofReal |a⁻¹| * weightedTailNorm s u := by
    rw [hfun]
    exact weightedTailNorm_smul s a⁻¹ u
  have hnormfinite : weightedTailNorm s (fun x => u x / a) < ⊤ := by
    rw [hscale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite
  have hnormreal : (weightedTailNorm s (fun x => u x / a)).toReal = 1 := by
    rw [hscale]
    rw [ENNReal.toReal_ofReal_mul _ _ (abs_nonneg _)]
    change |a⁻¹| * a = 1
    rw [abs_of_pos (inv_pos.mpr ha)]
    exact inv_mul_cancel₀ (ne_of_gt ha)
  exact ⟨hnormfinite, hnormreal⟩

end MathLeanDirichletHeatKernelBounds.Internal
