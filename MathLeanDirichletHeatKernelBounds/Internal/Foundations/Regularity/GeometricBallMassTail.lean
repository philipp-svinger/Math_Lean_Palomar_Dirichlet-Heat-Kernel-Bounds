/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import Mathlib.Analysis.SpecificLimits.Basic

/-! Ordinary tails from unnormalized spatial mass on geometric balls. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal BigOperators

private theorem tailShellIntegral_le_ball_mass
    {d : ℕ} {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) (j : ℕ) :
    tailShellIntegral s x₀ r 2 j u t ≤
      ENNReal.ofReal (((2 : ℝ) ^ j * r) ^ (-((d : ℝ) + 2 * s))) *
        ∫⁻ y in ball x₀ ((2 : ℝ) ^ (j + 1) * r), ENNReal.ofReal |u (t, y)| := by
  let a := (2 : ℝ) ^ j * r
  let p := (d : ℝ) + 2 * s
  have ha : 0 < a := mul_pos (by positivity) hr
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hShell : MeasurableSet (tailShell x₀ r 2 j) :=
    measurableSet_ball.diff measurableSet_ball
  have hPoint :
      ∀ᵐ y ∂(volume : Measure (Space d)).restrict (tailShell x₀ r 2 j),
        ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ p) ≤
          ENNReal.ofReal (a ^ (-p)) * ENNReal.ofReal |u (t, y)| := by
    filter_upwards [ae_restrict_mem hShell] with y hy
    change y ∈ ball x₀ ((2 : ℝ) ^ (j + 1) * r) \ ball x₀ a at hy
    have hDist : a ≤ ‖y - x₀‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hy.2
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), mul_comm (a ^ (-p))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hDist (neg_nonpos.mpr hp)) (abs_nonneg _)
  calc
    tailShellIntegral s x₀ r 2 j u t ≤
        ∫⁻ y in tailShell x₀ r 2 j, ENNReal.ofReal (a ^ (-p)) * ENNReal.ofReal |u (t, y)| :=
      lintegral_mono_ae hPoint
    _ = ENNReal.ofReal (a ^ (-p)) *
        (∫⁻ y in tailShell x₀ r 2 j, ENNReal.ofReal |u (t, y)|) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_mono_set (by
      intro y hy
      exact hy.1)) bot_le

/-- Ball masses of order `d + γ` control all the intervening dyadic
annuli with the optimal factor `r^γ`. The exterior term retains the
exact ordinary tail and ratio at the outer geometric radius. -/
theorem tail_le_of_geometric_ball_mass_power_exists
    {d : ℕ} {s γ : ℝ} (hs : 0 < s) (hγ : γ < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ) (x₀ : Space d) (t r A : ℝ) (N : ℕ),
        0 < r → 0 ≤ A →
        (∀ j < N, (∫⁻ y in ball x₀ ((2 : ℝ) ^ (j + 1) * r), ENNReal.ofReal |u (t, y)|) ≤
          ENNReal.ofReal (A * ((2 : ℝ) ^ (j + 1) * r) ^ ((d : ℝ) + γ))) →
        tail s r x₀ u t ≤ ENNReal.ofReal (C * A * r ^ γ) +
          ENNReal.ofReal ((r / ((2 : ℝ) ^ N * r)) ^ (2 * s)) *
            tail s ((2 : ℝ) ^ N * r) x₀ u t := by
  let p := (d : ℝ) + 2 * s
  let β := (d : ℝ) + γ
  let ratio := (2 : ℝ) ^ (γ - 2 * s)
  let B := (2 : ℝ) ^ β
  let C := B * (1 - ratio)⁻¹
  have hratio : 0 < ratio := Real.rpow_pos_of_pos (by norm_num) _
  have hratio₁ : ratio < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hγ)
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have hgap : 0 < 1 - ratio := sub_pos.mpr hratio₁
  refine ⟨C, mul_pos hB (inv_pos.mpr hgap), ?_⟩
  intro u x₀ t r A N hr hA hMass
  let R := (2 : ℝ) ^ N * r
  have hR : 0 < R := mul_pos (by positivity) hr
  have hK : 0 ≤ B * A * r ^ γ := by positivity
  have hEach (j : ℕ) (hj : j < N) : ENNReal.ofReal (r ^ (2 * s)) *
      tailShellIntegral s x₀ r 2 j u t ≤ ENNReal.ofReal ((B * A * r ^ γ) * ratio ^ j) := by
    let a := (2 : ℝ) ^ j * r
    have ha : 0 < a := mul_pos (by positivity) hr
    have ho : (2 : ℝ) ^ (j + 1) * r = 2 * a := by dsimp only [a]; rw [pow_succ]; ring
    have hBall := (tailShellIntegral_le_ball_mass hs hr x₀ u t j).trans
      (mul_le_mul_of_nonneg_left (hMass j hj) bot_le)
    change tailShellIntegral s x₀ r 2 j u t ≤
      ENNReal.ofReal (a ^ (-p)) * ENNReal.ofReal (A * ((2 : ℝ) ^ (j + 1) * r) ^ β) at hBall
    rw [ho, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)] at hBall
    have he : r ^ (2 * s) * (a ^ (-p) * (A * (2 * a) ^ β)) =
        (B * A * r ^ γ) * ratio ^ j := by
      have haPow : a ^ (-p) * a ^ β = a ^ (γ - 2 * s) := by
        rw [← Real.rpow_add ha, show -p + β = γ - 2 * s by dsimp only [p, β]; ring]
      have hPow (j : ℕ) : ((2 : ℝ) ^ j) ^ (γ - 2 * s) = ratio ^ j := by
        dsimp only [ratio]
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ)]
      calc
        _ = B * A * (r ^ (2 * s) * (a ^ (-p) * a ^ β)) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le]
          dsimp only [B]
          ring
        _ = B * A * (((2 : ℝ) ^ j) ^ (γ - 2 * s) * (r ^ (2 * s) * r ^ (γ - 2 * s))) := by
          rw [haPow, show a = (2 : ℝ) ^ j * r from rfl, Real.mul_rpow (by positivity) hr.le]
          ring
        _ = _ := by rw [hPow, ← Real.rpow_add hr, show 2 * s + (γ - 2 * s) = γ by ring]; ring
    refine (mul_le_mul_of_nonneg_left hBall bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), he]
  have hGeom : (∑ j ∈ Finset.range N, ratio ^ j) ≤ (1 - ratio)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hratio.le hratio₁]
    exact Summable.sum_le_tsum (Finset.range N) (fun j _ => pow_nonneg hratio.le j)
      (summable_geometric_of_lt_one hratio.le hratio₁)
  have hSum : (∑ j ∈ Finset.range N, ENNReal.ofReal (r ^ (2 * s)) *
      tailShellIntegral s x₀ r 2 j u t) ≤ ENNReal.ofReal (C * A * r ^ γ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal ((B * A * r ^ γ) * ratio ^ j) :=
        Finset.sum_le_sum fun j hj => hEach j (Finset.mem_range.mp hj)
      _ = ENNReal.ofReal ((B * A * r ^ γ) * ∑ j ∈ Finset.range N, ratio ^ j) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hK (pow_nonneg hratio.le j)),
          Finset.mul_sum]
      _ ≤ ENNReal.ofReal (C * A * r ^ γ) := ENNReal.ofReal_le_ofReal (by
        have h := mul_le_mul_of_nonneg_left hGeom hK
        exact h.trans_eq (by dsimp only [C]; ring))
  have hFar : ENNReal.ofReal (r ^ (2 * s)) *
        (∫⁻ y in (ball x₀ R)ᶜ, ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ p)) =
      ENNReal.ofReal ((r / R) ^ (2 * s)) * tail s R x₀ u t := by
    have he : (r / R) ^ (2 * s) * R ^ (2 * s) = r ^ (2 * s) := by
      rw [Real.div_rpow hr.le hR.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne']
    rw [tail, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hr.le hR.le) _), he]
  rw [tail_eq_geometric_shells s x₀ hr.le (show (1 : ℝ) ≤ 2 by norm_num) N u t,
    Finset.mul_sum]
  change _ + ENNReal.ofReal (r ^ (2 * s)) *
    (∫⁻ y in (ball x₀ R)ᶜ, ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ p)) ≤ _
  rw [hFar]
  exact add_le_add_left hSum _

end MathLeanDirichletHeatKernelBounds.Internal

end
