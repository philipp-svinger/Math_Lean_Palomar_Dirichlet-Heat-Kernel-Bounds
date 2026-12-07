/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Finite capped exponent choices for the homogeneous Besov iteration. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A finite, purely numerical capped exponent choice for the iteration in
Byun2023-main.tex, lines 1405--1490. This is not a PDE iteration theorem. -/
theorem capped_exponent_chain (d s gamma : ℝ)
    (hd : 0 < d) (hs : 0 < s) (_hs1 : s < 1)
    (hgamma : 0 < gamma) (hgamma_cap : gamma < min (2 * s) 1) :
    ∃ beta : ℝ, gamma < beta ∧ beta < min (2 * s) 1 ∧
    ∃ N : ℕ, 1 ≤ N ∧
      let q_n : ℕ → ℝ := fun n => (n : ℝ) + 2
      let raw_n : ℕ → ℝ := fun n => 2 * s * ((n : ℝ) + 1) / ((n : ℝ) + 2)
      let beta_n : ℕ → ℝ := fun n => min beta (raw_n n)
      (∀ n, 0 < beta_n n ∧ beta_n n ≤ beta ∧ beta_n n < 1 ∧
        beta_n n < 2 * s ∧ 0 < q_n n ∧ 0 < q_n n + 1 ∧
        beta_n n ≤ beta_n (n + 1) ∧
        beta_n (n + 1) ≤ (2 * s + q_n n * beta_n n) / (q_n n + 1)) ∧
      beta_n N = beta ∧
      (beta_n N * q_n N - d) / (q_n N + 1) > gamma ∧
      beta_n N - d / q_n N > gamma := by
  have hs2 : 0 < 2 * s := by positivity
  let cap := min (2 * s) 1
  let beta := (gamma + cap) / 2
  have hgamma_beta : gamma < beta := by
    dsimp [beta, cap]
    linarith
  have hbeta_cap : beta < cap := by
    dsimp [beta, cap]
    linarith
  have hbeta0 : 0 < beta := lt_trans hgamma hgamma_beta
  have hbeta2 : beta < 2 * s := lt_of_lt_of_le hbeta_cap (min_le_left _ _)
  have hbeta1 : beta < 1 := lt_of_lt_of_le hbeta_cap (min_le_right _ _)
  have hgap : 0 < beta - gamma := sub_pos.mpr hgamma_beta
  have hgap2 : 0 < 2 * s - beta := sub_pos.mpr hbeta2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max ((d + gamma) / (beta - gamma)) ((2 * s) / (2 * s - beta)) + 3)
  have hN1 : (d + gamma) / (beta - gamma) + 3 < (N : ℝ) := by
    have hm : (d + gamma) / (beta - gamma) ≤
        max ((d + gamma) / (beta - gamma)) ((2 * s) / (2 * s - beta)) := le_max_left _ _
    linarith
  have hN2 : (2 * s) / (2 * s - beta) + 3 < (N : ℝ) := by
    have hm : (2 * s) / (2 * s - beta) ≤
        max ((d + gamma) / (beta - gamma)) ((2 * s) / (2 * s - beta)) := le_max_right _ _
    linarith
  let q_n : ℕ → ℝ := fun n => (n : ℝ) + 2
  let raw_n : ℕ → ℝ := fun n => 2 * s * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  let beta_n : ℕ → ℝ := fun n => min beta (raw_n n)
  have hNge : 1 ≤ N := by
    have hfrac0 : 0 < (d + gamma) / (beta - gamma) :=
      div_pos (add_pos hd hgamma) hgap
    have hr : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN1, hfrac0]
    exact_mod_cast hr
  have hqpos (n : ℕ) : 0 < q_n n := by
    dsimp [q_n]
    positivity
  have hq1pos (n : ℕ) : 0 < q_n n + 1 := by positivity
  have hrawpos (n : ℕ) : 0 < raw_n n := by
    dsimp [raw_n]
    positivity
  have hrawle (n : ℕ) : raw_n n ≤ 2 * s := by
    have hq := hqpos n
    dsimp [raw_n]
    rw [div_le_iff₀ hq]
    nlinarith
  have hstep (n : ℕ) :
      raw_n (n + 1) = (2 * s + q_n n * raw_n n) / (q_n n + 1) := by
    dsimp [raw_n, q_n]
    push_cast
    have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) + 2 ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) + 1 ≠ 0 := by positivity
    have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hn0, hn1, hn2, hn3]
    ring
  have hrawmono (n : ℕ) : raw_n n ≤ raw_n (n + 1) := by
    rw [hstep n]
    apply (le_div_iff₀ (hq1pos n)).2
    nlinarith [hrawle n]
  have hrawsub (n : ℕ) : raw_n n = 2 * s - (2 * s) / q_n n := by
    dsimp [raw_n, q_n]
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn]
    ring
  have hqN1 : (d + gamma) / (beta - gamma) < q_n N := by
    dsimp [q_n]
    linarith [hN1]
  have hqN2 : (2 * s) / (2 * s - beta) < q_n N := by
    dsimp [q_n]
    linarith [hN2]
  have hrawN : beta ≤ raw_n N := by
    have hqN : 0 < q_n N := hqpos N
    have hfrac : (2 * s) / q_n N < 2 * s - beta := by
      apply (div_lt_iff₀ hqN).2
      have hm := (div_lt_iff₀ hgap2).1 hqN2
      nlinarith [hm]
    rw [hrawsub N]
    linarith
  have hA : d + gamma < q_n N * (beta - gamma) :=
    (div_lt_iff₀ hgap).1 hqN1
  have hgain : gamma < (beta * q_n N - d) / (q_n N + 1) := by
    apply (lt_div_iff₀ (hq1pos N)).2
    nlinarith [hA]
  have hgain' : gamma < beta - d / q_n N := by
    have hf : d / q_n N < beta - gamma := by
      apply (div_lt_iff₀ (hqpos N)).2
      nlinarith only [hA, hgamma]
    linarith only [hf]
  refine ⟨beta, hgamma_beta, ?_, N, hNge, ?_⟩
  · dsimp [cap] at hbeta_cap
    exact hbeta_cap
  · dsimp only [q_n, beta_n]
    refine ⟨?_, ?_⟩
    · intro n
      refine ⟨lt_min hbeta0 (hrawpos n), ?_⟩
      refine ⟨min_le_left _ _, ?_⟩
      refine ⟨(min_le_left _ _).trans_lt hbeta1, ?_⟩
      refine ⟨(min_le_left _ _).trans_lt hbeta2, ?_⟩
      refine ⟨?_, ?_⟩
      · positivity
      · refine ⟨?_, ?_⟩
        · positivity
        · refine ⟨?_, ?_⟩
          · apply le_min
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (hrawmono n)
          · rcases le_total beta (raw_n n) with hcap | hraw
            · rw [min_eq_left hcap]
              calc
                min beta (raw_n (n + 1)) ≤ beta := min_le_left _ _
                _ ≤ (2 * s + q_n n * beta) / (q_n n + 1) := by
                  apply (le_div_iff₀ (hq1pos n)).2
                  nlinarith [hbeta2]
            · rw [min_eq_right hraw]
              calc
                min beta (raw_n (n + 1)) ≤ raw_n (n + 1) := min_le_right _ _
                _ = (2 * s + q_n n * raw_n n) / (q_n n + 1) := hstep n
    · refine ⟨?_, ?_⟩
      · exact min_eq_left hrawN
      · refine ⟨?_, ?_⟩
        · change (min beta (raw_n N) * q_n N - d) / (q_n N + 1) > gamma
          rw [min_eq_left hrawN]
          exact hgain
        · change min beta (raw_n N) - d / q_n N > gamma
          rw [min_eq_left hrawN]
          exact hgain'

end MathLeanDirichletHeatKernelBounds.Internal
