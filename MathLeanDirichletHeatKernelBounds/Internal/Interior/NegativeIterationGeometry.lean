/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Negative-level dyadic scalar geometry for the Liao DG1 iteration. -/

@[expose] public section

open Filter
open scoped Topology

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- The decreasing radii and levels used in the negative-level iteration,
including their exact gaps and limits. -/
theorem negative_iteration_geometry (M : ℝ) (hM : 0 < M) :
    let dyadic : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
    let rho : ℕ → ℝ := fun n => (1 / 2 : ℝ) + dyadic (n + 1)
    let level : ℕ → ℝ := fun n => M / 2 + M * dyadic (n + 1)
    rho 0 = 1 ∧
    level 0 = M ∧
    (∀ n,
      (1 / 2 : ℝ) ≤ rho (n + 1) ∧
      rho (n + 1) < rho n ∧
      rho n ≤ 1 ∧
      rho n - rho (n + 1) = dyadic (n + 2) ∧
      level (n + 1) < level n ∧
      0 ≤ level (n + 1) ∧
      level n ≤ M ∧
      level n - level (n + 1) = M * dyadic (n + 2) ∧
      M / 2 < level n) ∧
    Tendsto rho atTop (nhds (1 / 2 : ℝ)) ∧
    Tendsto level atTop (nhds (M / 2)) := by
  let dyadic : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  let rho : ℕ → ℝ := fun n => (1 / 2 : ℝ) + dyadic (n + 1)
  let level : ℕ → ℝ := fun n => M / 2 + M * dyadic (n + 1)
  change
    rho 0 = 1 ∧
    level 0 = M ∧
    (∀ n,
      (1 / 2 : ℝ) ≤ rho (n + 1) ∧
      rho (n + 1) < rho n ∧
      rho n ≤ 1 ∧
      rho n - rho (n + 1) = dyadic (n + 2) ∧
      level (n + 1) < level n ∧
      0 ≤ level (n + 1) ∧
      level n ≤ M ∧
      level n - level (n + 1) = M * dyadic (n + 2) ∧
      M / 2 < level n) ∧
    Tendsto rho atTop (nhds (1 / 2 : ℝ)) ∧
    Tendsto level atTop (nhds (M / 2))
  have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdyadic_pos (n : ℕ) : 0 < dyadic n := by
    dsimp [dyadic]
    positivity
  have hdyadic_le_one (n : ℕ) : dyadic n ≤ 1 := by
    dsimp [dyadic]
    exact pow_le_one₀ hhalf_nonneg hhalf_le_one
  have hstep (n : ℕ) : dyadic (n + 1) = dyadic n * (1 / 2 : ℝ) := by
    dsimp [dyadic]
    rw [pow_succ]
  have hdyadic_half (n : ℕ) : dyadic (n + 1) ≤ 1 / 2 := by
    calc
      dyadic (n + 1) = dyadic n * (1 / 2 : ℝ) := hstep n
      _ ≤ 1 * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (hdyadic_le_one n) hhalf_nonneg
      _ = 1 / 2 := by ring
  have hrho_gap (n : ℕ) : rho n - rho (n + 1) = dyadic (n + 2) := by
    calc
      rho n - rho (n + 1) = dyadic (n + 1) - dyadic (n + 2) := by
        dsimp [rho]
        ring
      _ = dyadic (n + 1) - dyadic (n + 1) * (1 / 2 : ℝ) := by
        rw [hstep (n + 1)]
      _ = dyadic (n + 1) * (1 / 2 : ℝ) := by ring
      _ = dyadic (n + 2) := by rw [hstep (n + 1)]
  have hlevel_gap (n : ℕ) :
      level n - level (n + 1) = M * dyadic (n + 2) := by
    calc
      level n - level (n + 1) =
          M * (dyadic (n + 1) - dyadic (n + 2)) := by
        dsimp [level]
        ring
      _ = M * (dyadic (n + 1) - dyadic (n + 1) * (1 / 2 : ℝ)) := by
        rw [hstep (n + 1)]
      _ = M * dyadic (n + 1) * (1 / 2 : ℝ) := by ring
      _ = M * dyadic (n + 2) := by rw [hstep (n + 1)]; ring
  have hrho_decreasing (n : ℕ) : rho (n + 1) < rho n := by
    have hgap := hrho_gap n
    have hpos := hdyadic_pos (n + 2)
    linarith only [hgap, hpos]
  have hrho_half_next (n : ℕ) : (1 / 2 : ℝ) ≤ rho (n + 1) := by
    dsimp [rho]
    linarith [hdyadic_pos ((n + 1) + 1)]
  have hrho_le_one (n : ℕ) : rho n ≤ 1 := by
    dsimp [rho]
    linarith only [hdyadic_half n]
  have hlevel_decreasing (n : ℕ) : level (n + 1) < level n := by
    have hgap := hlevel_gap n
    have hpos := mul_pos hM (hdyadic_pos (n + 2))
    linarith only [hgap, hpos]
  have hlevel_nonneg (n : ℕ) : 0 ≤ level (n + 1) := by
    dsimp [level, dyadic]
    positivity
  have hlevel_le (n : ℕ) : level n ≤ M := by
    have hprod := mul_le_mul_of_nonneg_left (hdyadic_half n) hM.le
    dsimp [level]
    calc
      M / 2 + M * dyadic (n + 1) ≤ M / 2 + M * (1 / 2 : ℝ) :=
        add_le_add_right hprod _
      _ = M := by ring
  have hlevel_gt_half (n : ℕ) : M / 2 < level n := by
    have hpos := mul_pos hM (hdyadic_pos (n + 1))
    dsimp [level]
    linarith only [hpos]
  have hrho_zero : rho 0 = 1 := by
    dsimp [rho, dyadic]
    norm_num
  have hlevel_zero : level 0 = M := by
    dsimp [level, dyadic]
    norm_num
    ring
  have hgeometry : ∀ n,
      (1 / 2 : ℝ) ≤ rho (n + 1) ∧
      rho (n + 1) < rho n ∧
      rho n ≤ 1 ∧
      rho n - rho (n + 1) = dyadic (n + 2) ∧
      level (n + 1) < level n ∧
      0 ≤ level (n + 1) ∧
      level n ≤ M ∧
      level n - level (n + 1) = M * dyadic (n + 2) ∧
      M / 2 < level n := by
    intro n
    exact ⟨hrho_half_next n, hrho_decreasing n, hrho_le_one n,
      hrho_gap n, hlevel_decreasing n, hlevel_nonneg n, hlevel_le n,
      hlevel_gap n, hlevel_gt_half n⟩
  have hdyadic_tendsto : Tendsto dyadic atTop (nhds (0 : ℝ)) := by
    simpa [dyadic] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
  have hshift_eq :
      (fun n : ℕ => dyadic (n + 1)) = fun n => dyadic n * (1 / 2 : ℝ) := by
    funext n
    exact hstep n
  have hshift_tendsto :
      Tendsto (fun n : ℕ => dyadic (n + 1)) atTop (nhds (0 : ℝ)) := by
    rw [hshift_eq]
    simpa only [zero_mul] using hdyadic_tendsto.mul_const (1 / 2 : ℝ)
  have hrho_tendsto : Tendsto rho atTop (nhds (1 / 2 : ℝ)) := by
    simpa [rho] using tendsto_const_nhds.add hshift_tendsto
  have hlevel_tendsto : Tendsto level atTop (nhds (M / 2)) := by
    have hsum_tendsto :
        Tendsto (fun n : ℕ => M / 2 + M * dyadic (n + 1)) atTop
          (nhds (M / 2 + M * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hshift_tendsto)
    simpa [level] using hsum_tendsto
  exact ⟨hrho_zero, hlevel_zero, hgeometry, hrho_tendsto, hlevel_tendsto⟩

/-- Divide a scalar low-set recurrence by the positive scale `delta` and
rewrite its level term in normalized form. -/
theorem normalized_lowset_step
    (q C B delta prev next : ℝ) (n : ℕ)
    (hdelta : 0 < delta) (hprev : 0 ≤ prev) :
    next ≤ C * delta ^ (-q / 2) * B ^ n * prev ^ (q / 2) →
      next / delta ≤
        C * delta ^ (-1 : ℝ) * B ^ n * (prev / delta) ^ (q / 2) := by
  intro hrec
  have hdiv :
      next / delta ≤
        (C * delta ^ (-q / 2) * B ^ n * prev ^ (q / 2)) / delta :=
    div_le_div_of_nonneg_right hrec hdelta.le
  have hscale :
      (C * delta ^ (-q / 2) * B ^ n * prev ^ (q / 2)) / delta =
        C * delta ^ (-1 : ℝ) * B ^ n * (prev / delta) ^ (q / 2) := by
    rw [show (-q / 2 : ℝ) = -(q / 2) by ring]
    rw [Real.rpow_neg hdelta.le]
    rw [Real.rpow_neg_one]
    rw [Real.div_rpow hprev hdelta.le]
    ring
  rw [hscale] at hdiv
  exact hdiv

end MathLeanDirichletHeatKernelBounds.Internal.Interior
