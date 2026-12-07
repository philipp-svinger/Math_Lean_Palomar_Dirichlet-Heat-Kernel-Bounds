/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite dyadic telescoping for scalar coefficients. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

theorem dyadic_coefficient_telescoping_bound
    {epsilon r A : ℝ} (hepsilon : 0 < epsilon) (hr : 0 < r)
    (hA : 0 ≤ A) (N : ℕ) (q : ℝ → ℝ)
    (hincrement : ∀ j : ℕ, j < N →
      |q ((2 : ℝ) ^ j * r) - q ((2 : ℝ) ^ (j + 1) * r)| ≤
        A * ((2 : ℝ) ^ j * r) ^ epsilon) :
    |q r - q ((2 : ℝ) ^ N * r)| ≤
      (A / ((2 : ℝ) ^ epsilon - 1)) *
        ((2 : ℝ) ^ N * r) ^ epsilon := by
  let b : ℝ := (2 : ℝ) ^ epsilon
  let den : ℝ := b - 1
  let scale : ℕ → ℝ := fun j => (2 : ℝ) ^ j * r
  have hb : 1 < b := by
    dsimp [b]
    have h := Real.rpow_lt_rpow
      (show (0 : ℝ) ≤ 1 by norm_num)
      (show (1 : ℝ) < 2 by norm_num) hepsilon
    simpa using h
  have hden : 0 < den := by
    dsimp [den]
    exact sub_pos.mpr hb
  have hdenEq : 1 + den = b := by
    dsimp [den]
    ring
  have hdiv : A / den * den = A := div_mul_cancel₀ A hden.ne'
  have hAdiv : 0 ≤ A / den := div_nonneg hA hden.le
  have hAcoef : A / den + A = (A / den) * b := by
    calc
      A / den + A = A / den + (A / den * den) := by rw [hdiv]
      _ = (A / den) * (1 + den) := by ring
      _ = (A / den) * b := by rw [hdenEq]
  have htelescoped : ∀ n : ℕ, n ≤ N →
      |q r - q (scale n)| ≤ (A / den) * (scale n) ^ epsilon := by
    intro n
    induction n with
    | zero =>
        intro _
        simpa [scale] using
          (mul_nonneg hAdiv (Real.rpow_nonneg hr.le epsilon))
    | succ n ih =>
        intro hn
        have hnlt : n < N := Nat.lt_of_succ_le hn
        have hprevious := ih (Nat.le_of_succ_le hn)
        have hstep := hincrement n hnlt
        have hscaleNonneg : 0 ≤ scale n := by
          dsimp [scale]
          positivity
        have hscaleSucc : scale (n + 1) = 2 * scale n := by
          dsimp [scale]
          rw [pow_succ]
          ring
        have hpow : (scale (n + 1)) ^ epsilon =
            b * (scale n) ^ epsilon := by
          rw [hscaleSucc,
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
              hscaleNonneg]
        calc
          |q r - q (scale (n + 1))| =
              |(q r - q (scale n)) +
                (q (scale n) - q (scale (n + 1)))| := by
            congr 1
            ring
          _ ≤ |q r - q (scale n)| +
                |q (scale n) - q (scale (n + 1))| := abs_add_le _ _
          _ ≤ (A / den) * (scale n) ^ epsilon +
                A * (scale n) ^ epsilon := add_le_add hprevious hstep
          _ = (A / den) * (b * (scale n) ^ epsilon) := by
            calc
              _ = (A / den + A) * (scale n) ^ epsilon := by ring
              _ = ((A / den) * b) * (scale n) ^ epsilon := by rw [hAcoef]
              _ = (A / den) * (b * (scale n) ^ epsilon) := by ring
          _ = (A / den) * (scale (n + 1)) ^ epsilon := by rw [hpow]
  have hfinal := htelescoped N le_rfl
  simpa [scale, b, den] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal

end
