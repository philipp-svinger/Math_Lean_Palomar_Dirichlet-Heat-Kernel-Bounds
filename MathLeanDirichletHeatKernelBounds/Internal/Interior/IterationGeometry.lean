/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Literal radius, time-window, and level geometry for Byun's unit-cylinder
iteration. -/

@[expose] public section

open Filter
open scoped Topology

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- The dyadic radii and levels used in the unit-cylinder iteration, together
with their exact gaps, limits, and induced parabolic time-window inclusions. -/
theorem unit_iteration_geometry (N : ℝ) (hN : 0 < N) :
    let dyadic : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
    let rho : ℕ → ℝ := fun n => (1 / 2 : ℝ) + dyadic (n + 2)
    let mid : ℕ → ℝ := fun n => (rho n + rho (n + 1)) / 2
    let level : ℕ → ℝ := fun n => N + N * (1 - dyadic n)
    (∀ n,
      (1 / 2 : ℝ) < rho (n + 1) ∧
      rho (n + 1) < mid n ∧
      mid n < rho n ∧
      rho n ≤ 3 / 4 ∧
      (3 / 4 : ℝ) < 1 ∧
      rho n - rho (n + 1) = dyadic (n + 3) ∧
      rho n - mid n = dyadic (n + 4) ∧
      N ≤ level n ∧
      level n < level (n + 1) ∧
      level (n + 1) < 2 * N ∧
      level (n + 1) - level n = N * dyadic (n + 1)) ∧
    (∀ s : ℝ, 0 < s → ∀ n,
      Set.Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ⊆
        Set.Ioo (-(rho (n + 1) ^ (2 * s))) 0 ∧
      Set.Ioo (-(rho (n + 1) ^ (2 * s))) 0 ⊆
        Set.Ioo (-(mid n ^ (2 * s))) 0 ∧
      Set.Ioo (-(mid n ^ (2 * s))) 0 ⊆
        Set.Ioo (-(rho n ^ (2 * s))) 0 ∧
      Set.Ioo (-(rho n ^ (2 * s))) 0 ⊆
        Set.Ioo (-(1 : ℝ) ^ (2 * s)) 0) ∧
    Tendsto rho atTop (nhds (1 / 2 : ℝ)) ∧
    Tendsto level atTop (nhds (2 * N)) := by
  let dyadic : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  let rho : ℕ → ℝ := fun n => (1 / 2 : ℝ) + dyadic (n + 2)
  let mid : ℕ → ℝ := fun n => (rho n + rho (n + 1)) / 2
  let level : ℕ → ℝ := fun n => N + N * (1 - dyadic n)
  have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdyadic_pos (n : ℕ) : 0 < dyadic n := by
    dsimp [dyadic]
    positivity
  have hdyadic_le_one (n : ℕ) : dyadic n ≤ 1 := by
    dsimp [dyadic]
    exact pow_le_one₀ hhalf_nonneg hhalf_le_one
  have hdyadic_step (n : ℕ) : dyadic (n + 1) = dyadic n * (1 / 2 : ℝ) := by
    dsimp [dyadic]
    rw [pow_succ]
  have hdyadic_decreasing (n : ℕ) : dyadic (n + 1) < dyadic n := by
    rw [hdyadic_step]
    nlinarith [hdyadic_pos n]
  have hdyadic_shift_two (n : ℕ) :
      dyadic (n + 2) = (1 / 2 : ℝ) ^ 2 * dyadic n := by
    dsimp [dyadic]
    rw [Nat.add_comm n 2, pow_add]
  have hdyadic_gap (n : ℕ) :
      dyadic (n + 3) = dyadic (n + 2) * (1 / 2 : ℝ) := by
    exact hdyadic_step (n + 2)
  have hrho_gap (n : ℕ) : rho n - rho (n + 1) = dyadic (n + 3) := by
    calc
      rho n - rho (n + 1) = dyadic (n + 2) - dyadic ((n + 1) + 2) := by
        dsimp [rho]
        ring
      _ = dyadic (n + 2) - dyadic (n + 2 + 1) := by
        rw [show (n + 1) + 2 = n + 2 + 1 by rfl]
      _ = dyadic (n + 2) - dyadic (n + 2) * (1 / 2 : ℝ) := by
        rw [hdyadic_step (n + 2)]
      _ = dyadic (n + 3) := by rw [hdyadic_gap n]; ring
  have hrho_mid_gap (n : ℕ) : rho n - mid n = dyadic (n + 4) := by
    have hindex : n + 4 = (n + 3) + 1 := by rfl
    have hlast : dyadic (n + 4) = dyadic (n + 3) * (1 / 2 : ℝ) := by
      rw [hindex, hdyadic_step]
    calc
      rho n - mid n = (rho n - rho (n + 1)) / 2 := by
        dsimp [mid]
        ring
      _ = dyadic (n + 3) / 2 := by rw [hrho_gap]
      _ = dyadic (n + 4) := by rw [hlast]; ring
  have hrho_decreasing (n : ℕ) : rho (n + 1) < rho n := by
    have h := hrho_gap n
    have hp := hdyadic_pos (n + 3)
    linarith
  have hrho_half_next (n : ℕ) : (1 / 2 : ℝ) < rho (n + 1) := by
    dsimp [rho]
    linarith [hdyadic_pos ((n + 1) + 2)]
  have hmid_lower (n : ℕ) : rho (n + 1) < mid n := by
    dsimp [mid]
    linarith [hrho_decreasing n]
  have hmid_upper (n : ℕ) : mid n < rho n := by
    dsimp [mid]
    linarith [hrho_decreasing n]
  have hdyadic_le_quarter (n : ℕ) : dyadic (n + 2) ≤ 1 / 4 := by
    calc
      dyadic (n + 2) = (1 / 2 : ℝ) ^ 2 * dyadic n := hdyadic_shift_two n
      _ ≤ (1 / 2 : ℝ) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (hdyadic_le_one n) (by positivity)
      _ = 1 / 4 := by norm_num
  have hrho_le_three_quarters (n : ℕ) : rho n ≤ 3 / 4 := by
    dsimp [rho]
    linarith [hdyadic_le_quarter n]
  have hlevel_step (n : ℕ) :
      level (n + 1) - level n = N * dyadic (n + 1) := by
    dsimp [level]
    rw [hdyadic_step]
    ring
  have hlevel_lower (n : ℕ) : N ≤ level n := by
    have hnonneg : 0 ≤ N * (1 - dyadic n) :=
      mul_nonneg hN.le (sub_nonneg.mpr (hdyadic_le_one n))
    dsimp [level]
    linarith
  have hlevel_strict (n : ℕ) : level n < level (n + 1) := by
    have hstep := hlevel_step n
    have hpos := mul_pos hN (hdyadic_pos (n + 1))
    linarith
  have hlevel_upper (n : ℕ) : level (n + 1) < 2 * N := by
    have hpos := mul_pos hN (hdyadic_pos (n + 1))
    dsimp [level]
    nlinarith
  have hgeometry : ∀ n,
      (1 / 2 : ℝ) < rho (n + 1) ∧
      rho (n + 1) < mid n ∧
      mid n < rho n ∧
      rho n ≤ 3 / 4 ∧
      (3 / 4 : ℝ) < 1 ∧
      rho n - rho (n + 1) = dyadic (n + 3) ∧
      rho n - mid n = dyadic (n + 4) ∧
      N ≤ level n ∧
      level n < level (n + 1) ∧
      level (n + 1) < 2 * N ∧
      level (n + 1) - level n = N * dyadic (n + 1) := by
    intro n
    exact ⟨hrho_half_next n, hmid_lower n, hmid_upper n,
      hrho_le_three_quarters n, by norm_num, hrho_gap n, hrho_mid_gap n,
      hlevel_lower n, hlevel_strict n, hlevel_upper n, hlevel_step n⟩
  have htime_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
      (s : ℝ) (hs : 0 < s) :
      Set.Ioo (-(a ^ (2 * s))) 0 ⊆ Set.Ioo (-(b ^ (2 * s))) 0 := by
    apply Set.Ioo_subset_Ioo
    · have hp := Real.rpow_le_rpow ha hab (by positivity : 0 ≤ 2 * s)
      linarith
    · exact le_rfl
  have htime : ∀ s : ℝ, 0 < s → ∀ n,
      Set.Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ⊆
        Set.Ioo (-(rho (n + 1) ^ (2 * s))) 0 ∧
      Set.Ioo (-(rho (n + 1) ^ (2 * s))) 0 ⊆
        Set.Ioo (-(mid n ^ (2 * s))) 0 ∧
      Set.Ioo (-(mid n ^ (2 * s))) 0 ⊆
        Set.Ioo (-(rho n ^ (2 * s))) 0 ∧
      Set.Ioo (-(rho n ^ (2 * s))) 0 ⊆
        Set.Ioo (-(1 : ℝ) ^ (2 * s)) 0 := by
    intro s hs n
    have hnext_nonneg : 0 ≤ rho (n + 1) :=
      le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (hrho_half_next n).le
    have hmid_nonneg : 0 ≤ mid n := le_trans hnext_nonneg (hmid_lower n).le
    have hrho_nonneg : 0 ≤ rho n := le_trans hnext_nonneg (hrho_decreasing n).le
    have hrho_le_one : rho n ≤ 1 := le_trans (hrho_le_three_quarters n) (by norm_num)
    exact ⟨
      htime_subset (a := (1 / 2 : ℝ)) (b := rho (n + 1)) (by norm_num)
        (hrho_half_next n).le s hs,
      htime_subset (a := rho (n + 1)) (b := mid n) hnext_nonneg
        (hmid_lower n).le s hs,
      htime_subset (a := mid n) (b := rho n) hmid_nonneg
        (hmid_upper n).le s hs,
      htime_subset (a := rho n) (b := (1 : ℝ)) hrho_nonneg hrho_le_one s hs⟩
  have hdyadic_tendsto : Tendsto dyadic atTop (nhds (0 : ℝ)) := by
    simpa [dyadic] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  have hshift_eq : (fun n : ℕ => dyadic (n + 2)) =
      fun n => dyadic n * (1 / 2 : ℝ) ^ 2 := by
    funext n
    simpa only [mul_comm] using hdyadic_shift_two n
  have hshift_tendsto : Tendsto (fun n : ℕ => dyadic (n + 2)) atTop (nhds (0 : ℝ)) := by
    rw [hshift_eq]
    simpa only [zero_mul] using hdyadic_tendsto.mul_const ((1 / 2 : ℝ) ^ 2)
  have hrho_tendsto : Tendsto rho atTop (nhds (1 / 2 : ℝ)) := by
    simpa [rho] using tendsto_const_nhds.add hshift_tendsto
  have hscaled_tendsto : Tendsto (fun n : ℕ => (-N) * dyadic n) atTop
      (nhds ((-N) * 0)) := tendsto_const_nhds.mul hdyadic_tendsto
  have hlevel_formula_tendsto : Tendsto (fun n : ℕ => 2 * N + (-N) * dyadic n)
      atTop (nhds (2 * N + (-N) * 0)) := tendsto_const_nhds.add hscaled_tendsto
  have hlevel_eq : (fun n : ℕ => level n) = fun n => 2 * N + (-N) * dyadic n := by
    funext n
    dsimp [level]
    ring
  have hlevel_tendsto : Tendsto level atTop (nhds (2 * N)) := by
    change Tendsto (fun n => level n) atTop (nhds (2 * N))
    rw [hlevel_eq]
    simpa only [mul_zero, add_zero] using hlevel_formula_tendsto
  exact ⟨hgeometry, htime, hrho_tendsto, hlevel_tendsto⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
