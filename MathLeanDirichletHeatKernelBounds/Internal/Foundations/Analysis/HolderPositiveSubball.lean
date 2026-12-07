/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A direct Hölder-height estimate gives a positive subball with a radius
depending only on the fixed height and Hölder constants. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric

/-- A Hölder height at a marked point forces positivity on a uniform subball.
The chosen radius is independent of the outer scale and of the function. -/
theorem exists_positive_subball_of_holder_height
    {d : ℕ} (s C H : ℝ)
    (hs : 0 < s) (hC : 0 < C) (hH : 0 < H) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
        ∀ u : Space d → ℝ,
          (∀ x y : Space d,
            x ∈ ball (0 : Space d) (1 / 2 : ℝ) →
            y ∈ ball (0 : Space d) (1 / 2 : ℝ) →
            |u x - u y| ≤ H * ‖x - y‖ ^ s) →
          ∀ x : Space d, x ∈ ball (0 : Space d) (r / 16) →
            C * r ^ s ≤ u x →
            ball x (ρ * r) ⊆
              (ball (0 : Space d) r ∩ {y | 0 < u y}) := by
  let ρ : ℝ := min (1 / 4 : ℝ) ((C / (2 * H)) ^ (s⁻¹))
  have hbase : 0 < C / (2 * H) :=
    div_pos hC (mul_pos (by norm_num : 0 < (2 : ℝ)) hH)
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by norm_num) (Real.rpow_pos_of_pos hbase _)
  have hρle : ρ ≤ 1 / 4 := by
    dsimp [ρ]
    exact min_le_left _ _
  have hρlePowArg : ρ ≤ (C / (2 * H)) ^ (s⁻¹) := by
    dsimp [ρ]
    exact min_le_right _ _
  have hρpow : ρ ^ s ≤ C / (2 * H) := by
    calc
      ρ ^ s ≤ ((C / (2 * H)) ^ (s⁻¹)) ^ s :=
        Real.rpow_le_rpow (le_of_lt hρpos) hρlePowArg hs.le
      _ = C / (2 * H) := by
        rw [Real.rpow_inv_rpow (le_of_lt hbase) (ne_of_gt hs)]
  refine ⟨ρ, hρpos, hρle, ?_⟩
  intro r hrpos hrle u hholder x hx hxheight y hy
  have hxhalf : x ∈ ball (0 : Space d) (1 / 2 : ℝ) :=
    Metric.ball_subset_ball (by linarith) hx
  have hdistyx : dist y x < ρ * r := hy
  have hdistxy : dist x y < ρ * r := by
    rw [dist_comm]
    exact hdistyx
  have hnormxy : ‖x - y‖ < ρ * r := by
    simpa only [dist_eq_norm] using hdistxy
  have hxnorm : ‖x‖ < r / 16 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hrhoR : ρ * r ≤ r / 4 := by
    calc
      ρ * r ≤ (1 / 4 : ℝ) * r := mul_le_mul_of_nonneg_right hρle hrpos.le
      _ = r / 4 := by ring
  have htri : ‖y‖ ≤ dist x y + ‖x‖ := by
    have ht := dist_triangle y x (0 : Space d)
    rw [dist_zero_right, dist_zero_right, dist_comm y x] at ht
    exact ht
  have hyNorm : ‖y‖ < r := by
    linarith
  have hyBallR : y ∈ ball (0 : Space d) r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hyNorm
  have hyhalf : y ∈ ball (0 : Space d) (1 / 2 : ℝ) :=
    Metric.ball_subset_ball (by linarith) hyBallR
  have hnormpow : ‖x - y‖ ^ s ≤ (ρ * r) ^ s :=
    Real.rpow_le_rpow (norm_nonneg _) hnormxy.le hs.le
  have hcoeff : H * ρ ^ s ≤ C / 2 := by
    calc
      H * ρ ^ s ≤ H * (C / (2 * H)) :=
        mul_le_mul_of_nonneg_left hρpow hH.le
      _ = C / 2 := by
        field_simp [ne_of_gt hH]
  have hholderBound : |u x - u y| ≤ C * r ^ s / 2 := by
    calc
      |u x - u y| ≤ H * ‖x - y‖ ^ s := hholder x y hxhalf hyhalf
      _ ≤ H * (ρ * r) ^ s := mul_le_mul_of_nonneg_left hnormpow hH.le
      _ = H * (ρ ^ s * r ^ s) := by
        rw [Real.mul_rpow (le_of_lt hρpos) hrpos.le]
      _ ≤ (C / 2) * r ^ s := by
        calc
          H * (ρ ^ s * r ^ s) = (H * ρ ^ s) * r ^ s := by ring
          _ ≤ (C / 2) * r ^ s :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hrpos.le s)
      _ = C * r ^ s / 2 := by ring
  have hgap : 0 < C * r ^ s / 2 :=
    div_pos (mul_pos hC (Real.rpow_pos_of_pos hrpos s)) (by norm_num)
  have hypos : 0 < u y := by
    have hdiff : u x - u y ≤ C * r ^ s / 2 :=
      (le_abs_self (u x - u y)).trans hholderBound
    linarith
  change y ∈ ball (0 : Space d) r ∧ 0 < u y
  exact ⟨hyBallR, hypos⟩

end MathLeanDirichletHeatKernelBounds.Internal
end
