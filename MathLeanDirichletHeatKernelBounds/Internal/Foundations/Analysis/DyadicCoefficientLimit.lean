/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.DyadicCoefficientTelescoping
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common scalar limit for parabolic projection coefficients at
comparable radii. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter Metric
open scoped Topology

/-- A power estimate between comparable radii yields a single dyadic limit
with a quantitative error at every radius. The comparison with successive
dyadic radii rules out dependence on the initial choice of radius. -/
theorem exists_dyadic_coefficient_limit_of_comparable_scales
    {ε r₀ A : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) (hA : 0 ≤ A) (q : ℝ → ℝ)
    (hCompare : ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ r₀ → R ≤ 2 * r →
      |q r - q R| ≤ A * r ^ ε) :
    ∃ q₀ : ℝ,
      Tendsto (fun n : ℕ => q (r₀ * (1 / 2 : ℝ) ^ n)) atTop (𝓝 q₀) ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        |q r - q₀| ≤ (A + A / ((2 : ℝ) ^ ε - 1) * (2 : ℝ) ^ ε) * r ^ ε := by
  let ρ (n : ℕ) : ℝ := r₀ * (1 / 2 : ℝ) ^ n
  let D := A / ((2 : ℝ) ^ ε - 1)
  have hPow : 1 < (2 : ℝ) ^ ε := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) < 2) hε
  have hD : 0 ≤ D := div_nonneg hA (sub_nonneg.mpr hPow.le)
  have hρ₀ : ρ 0 = r₀ := by simp only [ρ, pow_zero, mul_one]
  have hρpos (n : ℕ) : 0 < ρ n := mul_pos hr₀ (pow_pos (by norm_num) n)
  have hρSucc (n : ℕ) : ρ (n + 1) = ρ n / 2 := by
    dsimp only [ρ]
    rw [pow_succ]
    ring
  have hρmono : Antitone ρ := antitone_nat_of_succ_le fun n => by
    rw [hρSucc]
    linarith only [(hρpos n).le]
  have hρTop (n : ℕ) : ρ n ≤ r₀ := (hρmono (Nat.zero_le n)).trans_eq hρ₀
  have hCancel (m N : ℕ) : (2 : ℝ) ^ N * ρ (m + N) = ρ m := by
    change (2 : ℝ) ^ N * (r₀ * (1 / 2 : ℝ) ^ (m + N)) = r₀ * (1 / 2 : ℝ) ^ m
    calc
      _ = r₀ * (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) := by
        rw [pow_add]
        ring
      _ = _ := by rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one]
  have hPairs (m n : ℕ) (hmn : m ≤ n) : |q (ρ n) - q (ρ m)| ≤ D * (ρ m) ^ ε := by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hStep (j : ℕ) (hj : j < N) : |q ((2 : ℝ) ^ j * ρ (m + N)) -
        q ((2 : ℝ) ^ (j + 1) * ρ (m + N))| ≤ A * ((2 : ℝ) ^ j * ρ (m + N)) ^ ε := by
      apply hCompare
      · exact mul_pos (pow_pos (by norm_num) _) (hρpos _)
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
          (hρpos _).le
      · calc
          _ ≤ (2 : ℝ) ^ N * ρ (m + N) := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hj)) (hρpos _).le
          _ = ρ m := hCancel m N
          _ ≤ r₀ := hρTop m
      · rw [pow_succ]
        exact (by ring : (2 : ℝ) ^ j * 2 * ρ (m + N) = 2 * (2 ^ j * ρ (m + N))).le
    have h := dyadic_coefficient_telescoping_bound hε (hρpos (m + N)) hA N q hStep
    rwa [hCancel m N] at h
  have hρLimit : Tendsto ρ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul r₀
  have hBoundLimit : Tendsto (fun n => D * ρ n ^ ε) atTop (𝓝 0) := by
    have hCont : ContinuousAt (fun x : ℝ => x ^ ε) 0 :=
      Real.continuousAt_rpow_const 0 ε (Or.inr hε.le)
    simpa only [Function.comp_apply, Real.zero_rpow hε.ne', mul_zero] using
      (hCont.tendsto.comp hρLimit).const_mul D
  have hCauchy : CauchySeq (fun n => q (ρ n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hBoundLimit.eventually (eventually_lt_nhds hη))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      exact (hPairs m n hmn).trans_lt (hN m hm)
    · exact (hPairs n m hnm).trans_lt (hN n hn)
  obtain ⟨q₀, hLimit⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hDyadic (m : ℕ) : |q (ρ m) - q₀| ≤ D * (ρ m) ^ ε := by
    apply le_of_tendsto (tendsto_const_nhds.sub hLimit).abs
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [abs_sub_comm]
    exact hPairs m n hn
  refine ⟨q₀, hLimit, ?_⟩
  intro r hr hrle
  obtain ⟨m, hLower, hUpper⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hr₀)
    ((div_le_iff₀ hr₀).mpr (by simpa only [one_mul] using hrle))
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  have hrρ : r ≤ ρ m := by
    change r ≤ r₀ * (1 / 2 : ℝ) ^ m
    rw [mul_comm]
    exact (div_le_iff₀ hr₀).mp hUpper
  have hρr : ρ m ≤ 2 * r := by
    have h := (lt_div_iff₀ hr₀).mp hLower
    rw [mul_comm] at h
    change ρ (m + 1) < r at h
    rw [hρSucc] at h
    linarith only [h]
  have hPowScale : (ρ m) ^ ε ≤ (2 : ℝ) ^ ε * r ^ ε := by
    have h := Real.rpow_le_rpow (hρpos m).le hρr hε.le
    rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at h
  calc
    |q r - q₀| ≤ |q r - q (ρ m)| + |q (ρ m) - q₀| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (q r - q (ρ m)) (q (ρ m) - q₀)
    _ ≤ A * r ^ ε + D * (ρ m) ^ ε := add_le_add
      (hCompare r (ρ m) hr hrρ (hρTop m) hρr) (hDyadic m)
    _ ≤ A * r ^ ε + D * ((2 : ℝ) ^ ε * r ^ ε) := by
      linarith only [mul_le_mul_of_nonneg_left hPowScale hD]
    _ = _ := by change A * r ^ ε + D * (2 ^ ε * r ^ ε) = (A + D * 2 ^ ε) * r ^ ε; ring

end MathLeanDirichletHeatKernelBounds.Internal
