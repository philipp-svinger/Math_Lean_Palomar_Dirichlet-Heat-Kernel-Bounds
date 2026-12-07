/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! A concrete globally `C¹` clipped logarithmic potential, with a quadratic
scalar remainder. This file supplies no weak-solution time chain rule. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology ContDiff Interval

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- Reciprocal of the positive-part shift; the parameter is used with `0 < ε`. -/
def clippedLogGradient (ε r : ℝ) : ℝ := 1 / (ε + max r 0)

/-- The primitive is defined by integration, including through the clipping point. -/
def clippedLogPotential (ε r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, clippedLogGradient ε x

theorem clippedLogGradient_abs_sub_le {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |clippedLogGradient ε a - clippedLogGradient ε b| ≤
      (1 / ε ^ 2) * |a - b| := by
  have ha : ε ≤ ε + max a 0 := le_add_of_nonneg_right (le_max_right a 0)
  have hb : ε ≤ ε + max b 0 := le_add_of_nonneg_right (le_max_right b 0)
  have ha0 : 0 < ε + max a 0 := hε.trans_le ha
  have hb0 : 0 < ε + max b 0 := hε.trans_le hb
  have hden : ε ^ 2 ≤ (ε + max a 0) * (ε + max b 0) := by
    simpa only [pow_two] using mul_le_mul ha hb hε.le ha0.le
  have hmax : |max b 0 - max a 0| ≤ |a - b| := by
    have h := (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul b a
    simpa only [id_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm b a] using h
  calc
    |clippedLogGradient ε a - clippedLogGradient ε b| =
        |max b 0 - max a 0| / ((ε + max a 0) * (ε + max b 0)) := by
      simp only [clippedLogGradient, one_div]
      rw [inv_sub_inv ha0.ne' hb0.ne', abs_div,
        abs_of_pos (mul_pos ha0 hb0)]
      have hnum : ε + max b 0 - (ε + max a 0) = max b 0 - max a 0 := by ring
      rw [hnum]
    _ ≤ |a - b| / ε ^ 2 := div_le_div₀ (abs_nonneg _) hmax (sq_pos_of_pos hε) hden
    _ = (1 / ε ^ 2) * |a - b| := by ring

theorem clippedLogGradient_lipschitz {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (1 / ε ^ 2)) (clippedLogGradient ε) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.toNNReal_of_nonneg
    (div_nonneg zero_le_one (sq_nonneg ε))]
  exact clippedLogGradient_abs_sub_le hε a b

theorem clippedLogGradient_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (clippedLogGradient ε) :=
  (clippedLogGradient_lipschitz hε).continuous

@[simp] theorem clippedLogGradient_zero (ε : ℝ) :
    clippedLogGradient ε 0 = 1 / ε := by
  simp only [clippedLogGradient, max_self, add_zero]

@[simp] theorem clippedLogPotential_zero (ε : ℝ) : clippedLogPotential ε 0 = 0 := by
  exact intervalIntegral.integral_same

theorem hasDerivAt_clippedLogPotential {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (clippedLogPotential ε) (clippedLogGradient ε r) r := by
  have hc := clippedLogGradient_continuous hε
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_clippedLogPotential {ε : ℝ} (hε : 0 < ε) :
    deriv (clippedLogPotential ε) = clippedLogGradient ε := by
  funext r
  exact (hasDerivAt_clippedLogPotential hε r).deriv

theorem contDiff_clippedLogPotential {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (clippedLogPotential ε) := by
  refine contDiff_one_iff_deriv.mpr ⟨?_, ?_⟩
  · exact fun r => (hasDerivAt_clippedLogPotential hε r).differentiableAt
  · rw [deriv_clippedLogPotential hε]
    exact clippedLogGradient_continuous hε

theorem clippedLogPotential_eq_log {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    clippedLogPotential ε r = Real.log (ε + r) - Real.log ε := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun y => Real.log (ε + y)) (clippedLogGradient ε x) x := by
    intro x hx
    have hx0 : 0 ≤ x := (show x ∈ Icc (0 : ℝ) r by
      simpa only [uIcc_of_le hr] using hx).1
    have hpos : 0 < ε + x := add_pos_of_pos_of_nonneg hε hx0
    simpa only [id_eq, clippedLogGradient, max_eq_left hx0] using
      ((hasDerivAt_id x).const_add ε).log hpos.ne'
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((clippedLogGradient_continuous hε).intervalIntegrable 0 r)
  simpa only [clippedLogPotential, add_zero] using heq

/-- A concrete global Taylor bound, with constant one rather than the optimal half. -/
theorem clippedLogPotential_quadratic_remainder {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |clippedLogPotential ε b - clippedLogPotential ε a -
        clippedLogGradient ε a * (b - a)| ≤ (1 / ε ^ 2) * |b - a| ^ 2 := by
  let F : ℝ → ℝ := fun x =>
    clippedLogPotential ε x - clippedLogGradient ε a * (x - a)
  have hd (x : ℝ) :
      HasDerivAt F (clippedLogGradient ε x - clippedLogGradient ε a) x := by
    simpa only [F, mul_one, id_eq, Pi.sub_def] using
      (hasDerivAt_clippedLogPotential hε x).sub
        (((hasDerivAt_id x).sub_const a).const_mul (clippedLogGradient ε a))
  have heq : (∫ x in a..b, clippedLogGradient ε x - clippedLogGradient ε a) =
      clippedLogPotential ε b - clippedLogPotential ε a -
        clippedLogGradient ε a * (b - a) := by
    calc
      _ = F b - F a := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hd x)
        (((clippedLogGradient_continuous hε).sub continuous_const).intervalIntegrable a b)
      _ = _ := by dsimp only [F]; ring
  have hbound : ∀ x ∈ Ι a b,
      ‖clippedLogGradient ε x - clippedLogGradient ε a‖ ≤ (1 / ε ^ 2) * |b - a| := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact (clippedLogGradient_abs_sub_le hε x a).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx))
        (div_nonneg zero_le_one (sq_nonneg ε)))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [heq, Real.norm_eq_abs] at h
  simpa only [pow_two, mul_assoc] using h

end MathLeanDirichletHeatKernelBounds.Internal.Variational
