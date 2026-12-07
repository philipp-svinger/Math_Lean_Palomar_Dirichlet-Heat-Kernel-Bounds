/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic.Ring

/-! Elementary rescaling estimates under an explicit global pointwise bound. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A globally bounded function with local order-`s` growth has the corresponding
global growth after rescaling. The global pointwise bound is an explicit premise. -/
theorem rescaled_global_growth_of_bounded_local_growth
    (s : ℝ) (hs : 0 < s) (x₀ : E) (u : E → ℝ)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (C : ℝ) (hC : 0 ≤ C)
    (H : ℝ) (hH : 0 ≤ H)
    (hglobal : ∀ y, |u y| ≤ H)
    (hlocal : ∀ y, y ∈ Metric.ball x₀ r₀ →
      |u y| ≤ C * ‖y - x₀‖ ^ s) :
    ∀ R : ℝ, 0 < R → ∀ x : E,
      |(R ^ s)⁻¹ * u (x₀ + R • x)| ≤
        (C + H / r₀ ^ s) * ‖x‖ ^ s := by
  intro R hR x
  have hRpow : 0 < R ^ s := Real.rpow_pos_of_pos hR s
  have hr₀pow : 0 < r₀ ^ s := Real.rpow_pos_of_pos hr₀ s
  have hinv : 0 ≤ (R ^ s)⁻¹ := inv_nonneg.mpr hRpow.le
  have hscale :
      (R ^ s)⁻¹ * (C * (R * ‖x‖) ^ s) = C * ‖x‖ ^ s := by
    calc
      (R ^ s)⁻¹ * (C * (R * ‖x‖) ^ s) =
          ((R ^ s)⁻¹ * R ^ s) * (C * ‖x‖ ^ s) := by
        rw [Real.mul_rpow hR.le (norm_nonneg x)]
        ring
      _ = C * ‖x‖ ^ s := by
        rw [inv_mul_cancel₀ (ne_of_gt hRpow)]
        simp
  by_cases hsmall : R * ‖x‖ < r₀
  · have hmem : x₀ + R • x ∈ Metric.ball x₀ r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR] using hsmall
    calc
      |(R ^ s)⁻¹ * u (x₀ + R • x)| =
          (R ^ s)⁻¹ * |u (x₀ + R • x)| := by
        rw [abs_mul, abs_of_nonneg hinv]
      _ ≤ (R ^ s)⁻¹ *
          (C * ‖(x₀ + R • x) - x₀‖ ^ s) :=
        mul_le_mul_of_nonneg_left (hlocal _ hmem) hinv
      _ = C * ‖x‖ ^ s := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        exact hscale
      _ ≤ (C + H / r₀ ^ s) * ‖x‖ ^ s :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (div_nonneg hH hr₀pow.le))
          (Real.rpow_nonneg (norm_nonneg x) s)
  · have hlarge : r₀ ≤ R * ‖x‖ := le_of_not_gt hsmall
    have hpow : r₀ ^ s ≤ R ^ s * ‖x‖ ^ s := by
      calc
        r₀ ^ s ≤ (R * ‖x‖) ^ s :=
          Real.rpow_le_rpow hr₀.le hlarge hs.le
        _ = R ^ s * ‖x‖ ^ s := Real.mul_rpow hR.le (norm_nonneg x)
    have hratio : H / R ^ s ≤ (H / r₀ ^ s) * ‖x‖ ^ s := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ hRpow hr₀pow).2
      calc
        H * r₀ ^ s ≤ H * (R ^ s * ‖x‖ ^ s) :=
          mul_le_mul_of_nonneg_left hpow hH
        _ = (H * ‖x‖ ^ s) * R ^ s := by ring
    calc
      |(R ^ s)⁻¹ * u (x₀ + R • x)| =
          (R ^ s)⁻¹ * |u (x₀ + R • x)| := by
        rw [abs_mul, abs_of_nonneg hinv]
      _ ≤ (R ^ s)⁻¹ * H :=
        mul_le_mul_of_nonneg_left (hglobal _) hinv
      _ = H / R ^ s := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ (H / r₀ ^ s) * ‖x‖ ^ s := hratio
      _ ≤ (C + H / r₀ ^ s) * ‖x‖ ^ s :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hC)
          (Real.rpow_nonneg (norm_nonneg x) s)

/-- Local order-`s` pairwise control is preserved by rescaling on any closed ball
whose image remains inside the original ball. -/
theorem rescaled_local_holder_of_local_holder
    (s : ℝ) (_hs : 0 < s) (x₀ : E) (u : E → ℝ)
    (r₀ : ℝ) (_hr₀ : 0 < r₀) (C : ℝ) (_hC : 0 ≤ C)
    (hlocal : ∀ y z, y ∈ Metric.ball x₀ r₀ → z ∈ Metric.ball x₀ r₀ →
      |u y - u z| ≤ C * ‖y - z‖ ^ s)
    (R L : ℝ) (hR : 0 < R) (_hL : 0 < L) (hRL : R * L < r₀) :
    ∀ x y, x ∈ Metric.closedBall (0 : E) L → y ∈ Metric.closedBall (0 : E) L →
      |(R ^ s)⁻¹ * u (x₀ + R • x) -
        (R ^ s)⁻¹ * u (x₀ + R • y)| ≤ C * ‖x - y‖ ^ s := by
  intro x y hx hy
  have hxnorm : ‖x‖ ≤ L := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hx
  have hynorm : ‖y‖ ≤ L := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hy
  have hxsmall : R * ‖x‖ < r₀ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxnorm hR.le) hRL
  have hysmall : R * ‖y‖ < r₀ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hynorm hR.le) hRL
  have hxmem : x₀ + R • x ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR] using hxsmall
  have hymem : x₀ + R • y ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR] using hysmall
  have hdiff :
      ‖(x₀ + R • x) - (x₀ + R • y)‖ = R * ‖x - y‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hRpow : 0 < R ^ s := Real.rpow_pos_of_pos hR s
  have hinv : 0 ≤ (R ^ s)⁻¹ := inv_nonneg.mpr hRpow.le
  have hscale :
      (R ^ s)⁻¹ * (C * (R * ‖x - y‖) ^ s) = C * ‖x - y‖ ^ s := by
    calc
      (R ^ s)⁻¹ * (C * (R * ‖x - y‖) ^ s) =
          ((R ^ s)⁻¹ * R ^ s) * (C * ‖x - y‖ ^ s) := by
        rw [Real.mul_rpow hR.le (norm_nonneg (x - y))]
        ring
      _ = C * ‖x - y‖ ^ s := by
        rw [inv_mul_cancel₀ (ne_of_gt hRpow)]
        simp
  calc
    |(R ^ s)⁻¹ * u (x₀ + R • x) -
        (R ^ s)⁻¹ * u (x₀ + R • y)| =
        |(R ^ s)⁻¹ * (u (x₀ + R • x) - u (x₀ + R • y))| := by
      rw [← mul_sub]
    _ = (R ^ s)⁻¹ * |u (x₀ + R • x) - u (x₀ + R • y)| := by
      rw [abs_mul, abs_of_nonneg hinv]
    _ ≤ (R ^ s)⁻¹ *
        (C * ‖(x₀ + R • x) - (x₀ + R • y)‖ ^ s) :=
      mul_le_mul_of_nonneg_left (hlocal _ _ hxmem hymem) hinv
    _ = C * ‖x - y‖ ^ s := by
      rw [hdiff]
      exact hscale

end MathLeanDirichletHeatKernelBounds.Internal
