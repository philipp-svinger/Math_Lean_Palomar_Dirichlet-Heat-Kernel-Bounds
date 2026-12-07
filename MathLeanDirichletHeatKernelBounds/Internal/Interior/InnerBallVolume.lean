/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Quantitative volume loss for the inner ball in a measure-persistence step. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open scoped ENNReal

private theorem inner_radius_power_bound {d : ℕ} (hd : 0 < d)
    (alpha : ℝ) (halpha : 0 < alpha) (halpha1 : alpha ≤ 1) :
    1 - alpha / 4 ≤ (1 - alpha / (4 * (d : ℝ))) ^ d := by
  have hd1 : 1 ≤ (d : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
  have hden : 0 < 4 * (d : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  have heps : 0 < alpha / (4 * (d : ℝ)) := div_pos halpha hden
  have heps_le : alpha / (4 * (d : ℝ)) ≤ (1 : ℝ) / 4 := by
    rw [div_le_iff₀ hden]
    nlinarith
  have hbernoulli := one_add_mul_le_pow
    (a := -(alpha / (4 * (d : ℝ)))) (by linarith) d
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd)
  have hleft : 1 + (d : ℝ) * (-(alpha / (4 * (d : ℝ)))) = 1 - alpha / 4 := by
    field_simp [hdne]
    ring
  have hright : 1 + -(alpha / (4 * (d : ℝ))) =
      1 - alpha / (4 * (d : ℝ)) := by ring
  rw [hleft, hright] at hbernoulli
  exact hbernoulli

/-- The ball of radius `beta * R`, with `beta = 1 - alpha / (4d)`, loses at most
`alpha / 4` of the outer ball's real volume. The radius and volume conclusions
hold uniformly in the center and positive outer radius. -/
theorem inner_ball_volume_loss {d : ℕ} (hd : 0 < d)
    (alpha : ℝ) (halpha : 0 < alpha) (halpha1 : alpha ≤ 1) :
    ∃ beta : ℝ,
      beta = 1 - alpha / (4 * (d : ℝ)) ∧
      (1 / 2 : ℝ) ≤ beta ∧ beta < 1 ∧ 0 < beta ∧
      ∀ (R : ℝ) (x₀ : Space d), 0 < R →
        (0 < (volume : Measure (Space d)) (Metric.ball x₀ (beta * R)) ∧
          (volume : Measure (Space d)) (Metric.ball x₀ (beta * R)) < ∞) ∧
        (0 < (volume : Measure (Space d)) (Metric.ball x₀ R) ∧
          (volume : Measure (Space d)) (Metric.ball x₀ R) < ∞) ∧
        Metric.ball x₀ (beta * R) ⊆ Metric.ball x₀ R ∧
        ((volume : Measure (Space d)) (Metric.ball x₀ (beta * R))).toReal ≥
          (1 - alpha / 4) *
            ((volume : Measure (Space d)) (Metric.ball x₀ R)).toReal ∧
        R - beta * R = alpha * R / (4 * (d : ℝ)) := by
  let beta : ℝ := 1 - alpha / (4 * (d : ℝ))
  have hdreal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < 4 * (d : ℝ) := mul_pos (by norm_num) hdreal
  have heps : 0 < alpha / (4 * (d : ℝ)) := div_pos halpha hden
  have heps_le : alpha / (4 * (d : ℝ)) ≤ (1 : ℝ) / 4 := by
    rw [div_le_iff₀ hden]
    have hd1 : 1 ≤ (d : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
    nlinarith [halpha1]
  have hbeta_lower : (3 / 4 : ℝ) ≤ beta := by
    dsimp [beta]
    linarith
  have hbeta_lt : beta < 1 := by
    dsimp [beta]
    linarith
  have hbeta_pos : 0 < beta := by linarith
  refine ⟨beta, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · linarith
  · exact hbeta_lt
  · exact hbeta_pos
  · intro R x₀ hR
    have hinnerR : 0 < beta * R := mul_pos hbeta_pos hR
    have hradle : beta * R ≤ R := by
      calc
        beta * R ≤ 1 * R := mul_le_mul_of_nonneg_right hbeta_lt.le hR.le
        _ = R := one_mul R
    have hinnerVolume := ball_volume_pos_finite x₀ hinnerR
    have houterVolume := ball_volume_pos_finite x₀ hR
    have hinnerScale :
        ((volume : Measure (Space d)) (Metric.ball x₀ (beta * R))).toReal =
          (beta * R) ^ d *
            ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal := by
      simpa only [Measure.real_def] using
        (ball_volume_real_eq_radius_pow hd x₀ hinnerR)
    have houterScale :
        ((volume : Measure (Space d)) (Metric.ball x₀ R)).toReal =
          R ^ d *
            ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal := by
      simpa only [Measure.real_def] using
        (ball_volume_real_eq_radius_pow hd x₀ hR)
    have hpower := inner_radius_power_bound hd alpha halpha halpha1
    have hrealBound :
        ((volume : Measure (Space d)) (Metric.ball x₀ (beta * R))).toReal ≥
          (1 - alpha / 4) *
            ((volume : Measure (Space d)) (Metric.ball x₀ R)).toReal := by
      calc
        (1 - alpha / 4) *
            ((volume : Measure (Space d)) (Metric.ball x₀ R)).toReal =
            (1 - alpha / 4) *
              (R ^ d * ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal) := by
                rw [houterScale]
        _ ≤ beta ^ d *
            (R ^ d * ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal) :=
              mul_le_mul_of_nonneg_right hpower
                (mul_nonneg (pow_nonneg hR.le _) (unit_ball_volume_real_pos hd).le)
        _ = ((volume : Measure (Space d)) (Metric.ball x₀ (beta * R))).toReal := by
              rw [hinnerScale, mul_pow]
              ring
    have hgap : R - beta * R = alpha * R / (4 * (d : ℝ)) := by
      dsimp [beta]
      field_simp [ne_of_gt hdreal]
      ring
    refine ⟨hinnerVolume, ?_⟩
    refine ⟨houterVolume, ?_⟩
    refine ⟨Metric.ball_subset_ball hradle, ?_⟩
    exact ⟨hrealBound, hgap⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
