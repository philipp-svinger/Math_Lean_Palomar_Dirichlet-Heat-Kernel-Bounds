/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedTailBounds
import Mathlib.Tactic.NormNum

/-! The radius-independent exact ordinary tail of a spatial constant. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

/-- The ordinary-tail radial coefficient is positive in every positive dimension. -/
theorem tail_radial_coefficient_pos {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) :
    0 < (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s) :=
  div_pos (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
    (mul_pos (by norm_num) hs)

/-- The ordinary tail of a constant has the same exact value at every center
and every positive radius. -/
theorem tail_const_eq {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (R : ℝ) (hR : 0 < R) (x0 : Space d) (a t : ℝ) :
    tail s R x0 (fun _ => a) t =
      ENNReal.ofReal
        (|a| * ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s))) := by
  have hOne : tail s R x0 (fun _ => (1 : ℝ)) t =
      ENNReal.ofReal
        ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) := by
    simpa only [mul_one] using
      Interior.ordinaryTail_constant_eq hd hs hR x0 1 (by norm_num) t
  calc
    tail s R x0 (fun _ => a) t =
        ENNReal.ofReal |a| * tail s R x0 (fun _ => (1 : ℝ)) t := by
      simpa only [mul_one] using tail_smul s R a x0 (fun _ => (1 : ℝ)) t
    _ = _ := by rw [hOne, ← ENNReal.ofReal_mul (abs_nonneg a)]

end MathLeanDirichletHeatKernelBounds.Internal
