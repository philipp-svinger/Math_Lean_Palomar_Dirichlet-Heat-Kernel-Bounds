/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InnerBallVolume
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Geometry and a uniform time fraction for measure persistence. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric
open scoped ENNReal

/-- The spatial shrink, intermediate cutoff radius, and positive time fraction can be chosen
uniformly in the outer radius and center. -/
theorem choose_uniform_persistence_geometry {d : ℕ} (hd : 0 < d)
    (s alpha Cnear Ctail Lambda : ℝ)
    (_hs : 0 < s) (halpha : 0 < alpha) (halpha1 : alpha ≤ 1)
    (hnear : 0 < Cnear) (htail : 0 < Ctail) (hLambda : 0 < Lambda) :
    ∃ beta gamma delta : ℝ,
      beta = 1 - alpha / (4 * (d : ℝ)) ∧
      gamma = (4 - beta) / 3 ∧
      0 < delta ∧ delta < 1 ∧
      ∀ (R : ℝ) (x₀ : Space d), 0 < R →
        ((3 * R / 2) / 2 ≤ beta * R ∧ beta * R < gamma * R ∧
            gamma * R ≤ 3 * R / 2) ∧
        (beta * R + 3 * (gamma * R)) / 4 = R ∧
        Metric.ball x₀ (beta * R) ⊆ Metric.ball x₀ R ∧
        ((volume : Measure (Space d)).real (Metric.ball x₀ (beta * R))) ≥
          (1 - alpha / 4) *
            ((volume : Measure (Space d)).real (Metric.ball x₀ R)) ∧
        0 < (volume : Measure (Space d)) (Metric.ball x₀ (beta * R)) ∧
        (volume : Measure (Space d)) (Metric.ball x₀ (beta * R)) < ∞ ∧
        0 < (volume : Measure (Space d)) (Metric.ball x₀ (gamma * R)) ∧
        (volume : Measure (Space d)) (Metric.ball x₀ (gamma * R)) < ∞ ∧
        0 < (volume : Measure (Space d)) (Metric.ball x₀ (3 * R / 2)) ∧
        (volume : Measure (Space d)) (Metric.ball x₀ (3 * R / 2)) < ∞ ∧
        0 < (volume : Measure (Space d)) (Metric.ball x₀ R) ∧
        (volume : Measure (Space d)) (Metric.ball x₀ R) < ∞ ∧
        gamma * R - beta * R = alpha * R / (3 * (d : ℝ)) ∧
        delta * R ^ (2 * s) *
            ((volume : Measure (Space d)).real (Metric.ball x₀ (gamma * R))) *
            (Cnear * Lambda * (gamma * R - beta * R) ^ (-(2 * s)) +
              Lambda * (2 * (gamma * R) / (gamma * R - beta * R)) ^
                ((d : ℝ) + 2 * s) *
                (((3 * R / 2) / 2) ^ (-(2 * s)) * (1 + Ctail))) ≤
          (alpha / 16) *
            ((volume : Measure (Space d)).real (Metric.ball x₀ R)) := by
  obtain ⟨beta, hbeta_eq, hbeta_half, hbeta_lt, _hbeta_pos, hballs⟩ :=
    inner_ball_volume_loss hd alpha halpha halpha1
  have hdreal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdreal_one : 1 ≤ (d : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
  have hden : 0 < 4 * (d : ℝ) := mul_pos (by norm_num) hdreal
  have halpha_fraction : alpha / (4 * (d : ℝ)) ≤ (1 : ℝ) / 4 := by
    rw [div_le_iff₀ hden]
    nlinarith [halpha1, hdreal_one]
  have hbeta_three_fourths : (3 / 4 : ℝ) ≤ beta := by
    rw [hbeta_eq]
    linarith
  have hbeta_pos : 0 < beta := by linarith [hbeta_half]
  let gamma : ℝ := (4 - beta) / 3
  have hgamma_pos : 0 < gamma := by
    dsimp [gamma]
    linarith [hbeta_lt]
  have hgamma_le : gamma ≤ 13 / 12 := by
    dsimp [gamma]
    nlinarith [hbeta_three_fourths]
  have hgamma_parent : gamma ≤ (3 / 2 : ℝ) := by
    linarith [hgamma_le]
  have hbeta_lt_gamma : beta < gamma := by
    dsimp [gamma]
    nlinarith [hbeta_lt]
  have hgapUnit_eq : gamma - beta = alpha / (3 * (d : ℝ)) := by
    dsimp [gamma]
    rw [hbeta_eq]
    field_simp [ne_of_gt hdreal]
    ring
  have hgapUnit_pos : 0 < gamma - beta := by
    rw [hgapUnit_eq]
    exact div_pos halpha (mul_pos (by norm_num) hdreal)
  let C0 : ℝ := gamma ^ d *
    (Cnear * Lambda * (gamma - beta) ^ (-(2 * s)) +
      Lambda * (2 * gamma / (gamma - beta)) ^ ((d : ℝ) + 2 * s) *
        ((3 / 4 : ℝ) ^ (-(2 * s)) * (1 + Ctail)))
  have hratioUnit_pos : 0 < 2 * gamma / (gamma - beta) :=
    div_pos (mul_pos (by norm_num) hgamma_pos) hgapUnit_pos
  have hC0_pos : 0 < C0 := by
    dsimp [C0]
    apply mul_pos
    · exact pow_pos hgamma_pos _
    · apply add_pos
      · exact mul_pos (mul_pos hnear hLambda)
          (Real.rpow_pos_of_pos hgapUnit_pos _)
      · exact mul_pos
          (mul_pos hLambda (Real.rpow_pos_of_pos hratioUnit_pos _))
          (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) _)
            (by linarith))
  let delta : ℝ := min (1 / 2 : ℝ) (alpha / (32 * C0))
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    positivity
  have hdelta_lt : delta < 1 := by
    dsimp [delta]
    exact (min_le_left _ _).trans_lt (by norm_num)
  have hdelta_le : delta ≤ alpha / (32 * C0) := by
    dsimp [delta]
    exact min_le_right _ _
  have hdelta_cost : delta * C0 ≤ alpha / 16 := by
    calc
      delta * C0 ≤ (alpha / (32 * C0)) * C0 :=
        mul_le_mul_of_nonneg_right hdelta_le hC0_pos.le
      _ = alpha / 32 := by
        field_simp [ne_of_gt hC0_pos]
      _ ≤ alpha / 16 := by linarith
  refine ⟨beta, gamma, delta, hbeta_eq, rfl, hdelta_pos, hdelta_lt, ?_⟩
  intro R x₀ hR
  let Parent : ℝ := 3 * R / 2
  let rho : ℝ := beta * R
  let sigma : ℝ := gamma * R
  have hParent_half : Parent / 2 = (3 / 4 : ℝ) * R := by
    dsimp [Parent]
    ring
  have hParent_pos : 0 < Parent := by
    dsimp [Parent]
    positivity
  have hrho_pos : 0 < rho := by
    dsimp [rho]
    exact mul_pos hbeta_pos hR
  have hsigma_pos : 0 < sigma := by
    dsimp [sigma]
    exact mul_pos hgamma_pos hR
  have hgap : sigma - rho = (gamma - beta) * R := by
    dsimp [sigma, rho]
    ring
  have hratio : 2 * sigma / (sigma - rho) = 2 * gamma / (gamma - beta) := by
    rw [hgap]
    dsimp [sigma]
    field_simp [ne_of_gt hR, ne_of_gt hgapUnit_pos]
  have hParent_half_le_rho : Parent / 2 ≤ rho := by
    rw [hParent_half]
    dsimp [rho]
    exact mul_le_mul_of_nonneg_right hbeta_three_fourths hR.le
  have hrho_lt_sigma : rho < sigma := by
    dsimp [rho, sigma]
    exact mul_lt_mul_of_pos_right hbeta_lt_gamma hR
  have hsigma_le_Parent : sigma ≤ Parent := by
    dsimp [sigma, Parent]
    calc
      gamma * R ≤ (3 / 2 : ℝ) * R :=
        mul_le_mul_of_nonneg_right hgamma_parent hR.le
      _ = 3 * R / 2 := by ring
  have hmiddle : (rho + 3 * sigma) / 4 = R := by
    dsimp [rho, sigma, gamma]
    ring
  rcases hballs R x₀ hR with
    ⟨hinnerVolume, houterVolume, hsubset, hinnerMass, _hinnerGap⟩
  have hinnerMassReal :
      (volume : Measure (Space d)).real (Metric.ball x₀ rho) ≥
        (1 - alpha / 4) *
          (volume : Measure (Space d)).real (Metric.ball x₀ R) := by
    simpa only [Measure.real_def, rho] using hinnerMass
  have hsigmaVolume := ball_volume_pos_finite x₀ hsigma_pos
  have hParentVolume := ball_volume_pos_finite x₀ hParent_pos
  have hVunit : 0 < (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) :=
    unit_ball_volume_real_pos hd
  have hvolSigma :
      (volume : Measure (Space d)).real (Metric.ball x₀ sigma) =
        sigma ^ d * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) :=
    ball_volume_real_eq_radius_pow hd x₀ hsigma_pos
  have hvolR :
      (volume : Measure (Space d)).real (Metric.ball x₀ R) =
        R ^ d * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) :=
    ball_volume_real_eq_radius_pow hd x₀ hR
  have hvolSigmaPower : sigma ^ d = gamma ^ d * R ^ d := by
    dsimp [sigma]
    rw [mul_pow]
  have hcost :
      R ^ (2 * s) *
          (volume : Measure (Space d)).real (Metric.ball x₀ sigma) *
          (Cnear * Lambda * (sigma - rho) ^ (-(2 * s)) +
            Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
              ((Parent / 2) ^ (-(2 * s)) * (1 + Ctail))) =
        R ^ d *
          (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) * C0 := by
    rw [hvolSigma, hvolSigmaPower, hratio, hgap, hParent_half]
    rw [Real.mul_rpow hgapUnit_pos.le hR.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) hR.le]
    rw [Real.rpow_neg hR.le (2 * s)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hR (2 * s))]
    dsimp [C0]
    ring
  have hscale_nonneg :
      0 ≤ R ^ d * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) :=
    mul_nonneg (pow_nonneg hR.le _) hVunit.le
  have hgapExact : sigma - rho = alpha * R / (3 * (d : ℝ)) := by
    rw [hgap, hgapUnit_eq]
    ring
  have hRadius : Parent / 2 ≤ rho ∧ rho < sigma ∧ sigma ≤ Parent :=
    ⟨hParent_half_le_rho, hrho_lt_sigma, hsigma_le_Parent⟩
  refine ⟨hRadius, hmiddle, hsubset, hinnerMassReal,
      hinnerVolume.1, hinnerVolume.2,
      hsigmaVolume.1, hsigmaVolume.2,
      hParentVolume.1, hParentVolume.2,
      houterVolume.1, houterVolume.2,
      hgapExact, ?_⟩
  rw [hvolR]
  have hscaled := mul_le_mul_of_nonneg_left hdelta_cost hscale_nonneg
  nlinarith only [hscaled, congrArg (delta * ·) hcost]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
