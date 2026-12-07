/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import Mathlib.Tactic.Linarith

/-! Compare the true mean oscillation to the deviation from a constant. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set

/-- The unnormalized oscillation about the actual mean is at most twice
the deviation from any constant, also on a zero-measure set. -/
theorem integral_abs_sub_average_le_twice_abs_sub_const
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (hu : Integrable u μ) (c : ℝ) :
    (∫ z, |u z - (⨍ x, u x ∂μ)| ∂μ) ≤ 2 * ∫ z, |u z - c| ∂μ := by
  let m := ⨍ z, u z ∂μ
  have hM : μ.real univ * m = ∫ z, u z ∂μ := by
    simpa only [m, smul_eq_mul] using measure_smul_average μ u
  have huDiff : Integrable (fun z => u z - c) μ := hu.sub (integrable_const c)
  have hn : Integrable (fun z => |u z - c|) μ := by simpa only [Real.norm_eq_abs] using huDiff.norm
  have hm : μ.real univ * |m - c| ≤ ∫ z, |u z - c| ∂μ := by
    have he : μ.real univ * (m - c) = ∫ z, u z - c ∂μ := by
      rw [mul_sub, hM, integral_sub hu (integrable_const c), integral_const, smul_eq_mul]
    rw [← abs_of_nonneg (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg), ← abs_mul, he]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => u z - c)
  have hInt : Integrable (fun z => |u z - m|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hu.sub (integrable_const m)).norm
  have hPoint (z : X) : |u z - m| ≤ |u z - c| + |m - c| := by
    rw [abs_sub_comm m c]
    exact abs_sub_le (u z) c m
  calc
    _ ≤ ∫ z, |u z - c| + |m - c| ∂μ :=
      integral_mono_ae hInt (hn.add (integrable_const |m - c|)) (Eventually.of_forall hPoint)
    _ = (∫ z, |u z - c| ∂μ) + μ.real univ * |m - c| := by
      rw [integral_add hn (integrable_const |m - c|), integral_const, smul_eq_mul]
    _ ≤ _ := by linarith only [hm]

end MathLeanDirichletHeatKernelBounds.Internal
