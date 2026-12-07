/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring

/-! A strict dyadic cover, including the endpoint where the target equals the
initial radius. Used below the source expansion argument; no canonical q or
supremum endpoint property is asserted. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Choose a genuinely larger dyadic radius covering a target. In particular,
target=initial radius still selects an exponent at least one. -/
theorem exists_dyadic_scale_strict_cover
    {r a : ℝ} (hr : 0 < r) (hra : r ≤ a) :
    ∃ N : ℕ, 1 ≤ N ∧ a < (2 : ℝ) ^ N * r ∧
      (2 : ℝ) ^ N * r ≤ 2 * a := by
  have hratio : 1 ≤ a / r := (le_div_iff₀ hr).2 (by simpa using hra)
  obtain ⟨n, hnlow, hnhigh⟩ :=
    exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_, ?_⟩
  · exact (div_lt_iff₀ hr).1 hnhigh
  · have hsmall : (2 : ℝ) ^ n * r ≤ a := (le_div_iff₀ hr).1 hnlow
    calc
      (2 : ℝ) ^ (n + 1) * r = 2 * ((2 : ℝ) ^ n * r) := by
        rw [pow_succ]
        ring
      _ ≤ 2 * a := mul_le_mul_of_nonneg_left hsmall (by norm_num)

end MathLeanDirichletHeatKernelBounds.Internal
