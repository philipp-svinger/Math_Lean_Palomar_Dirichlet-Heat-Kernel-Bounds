/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic

/-! Fixed negative-time strips eventually lie inside the original rescaled
time horizon of a sequence of vanishing radii. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter Set
open scoped Topology

/-- The growing old-time interval eventually contains each fixed backward
time strip. The actual radius condition for the original equation is
retained alongside the inclusion. -/
theorem eventually_old_time_horizon_contains
    {s : ℝ} (hs : 0 < s) (r : ℕ → ℝ)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hZero : Tendsto r atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) :
    ∀ᶠ n in atTop, 0 < r n ∧ r n * R ≤ 1 ∧
      Ioo (-(R ^ (2 * s))) 0 ⊆ Ioo (-(r n ^ (2 * s))⁻¹) 0 := by
  have hInv : 0 < R⁻¹ := inv_pos.mpr hR
  filter_upwards [hr, hZero.eventually (eventually_lt_nhds hInv)] with n hn hSmall
  have hProd : r n * R ≤ 1 := by
    exact (le_div_iff₀ hR).mp (by simpa only [one_div] using hSmall.le)
  have hPower : r n ^ (2 * s) * R ^ (2 * s) ≤ 1 := by
    rw [← Real.mul_rpow hn.le hR.le]
    exact Real.rpow_le_one (mul_nonneg hn.le hR.le) hProd (by positivity)
  have hTime : R ^ (2 * s) ≤ (r n ^ (2 * s))⁻¹ := by
    rw [← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hn _), mul_comm]
    exact hPower
  exact ⟨hn, hProd, Ioo_subset_Ioo_left (neg_le_neg hTime)⟩

end MathLeanDirichletHeatKernelBounds.Internal
