/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.InterpolationIteration

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.InterpolationIteration

open MathLeanDirichletHeatKernelBounds.Internal

/-- A finite outer L∞ bound and L² estimate on every pair of intermediate
radii yield the scale-correct L¹ bound on the half-radius cylinder. -/
theorem half_radius_L1_upgrade (κ C D L M R : ℝ) (F G : ℝ → ℝ)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hF : ∀ t, R / 2 ≤ t → t < R → 0 ≤ F t)
    (houter : ∀ t, R / 2 ≤ t → t < R → F t ≤ M)
    (hG : ∀ t, R / 2 ≤ t → t < R → 0 ≤ G t)
    (hL2L1 : ∀ t, R / 2 ≤ t → t < R →
      G t ≤ Real.sqrt (F t) * Real.sqrt L)
    (hL2estimate : ∀ x y, R / 2 ≤ x → x < y → y < R →
      F x ≤ C * ((y - x) ^ (-(κ / 2)) * G y + D)) :
    F (R / 2) ≤ 2 * ((C ^ 2 * L / (4 * (1 / (2 * (2 : ℝ) ^ κ)))) *
      (R / 4) ^ (-κ) + C * D) := by
  have hhalf : 0 < R / 2 := by positivity
  have hlt : R / 2 < R := by linarith
  have hsq : ∀ t, R / 2 ≤ t → t < R → (G t) ^ 2 ≤ F t * L := by
    intro t ht htR
    have hFt := hF t ht htR
    have hh := (sq_le_sq₀ (hG t ht htR)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
      (hL2L1 t ht htR)
    simpa [mul_pow, Real.sq_sqrt hFt, Real.sq_sqrt hL] using hh
  have h := local_bound_L1_of_L2 κ C D L M (R / 2) R F G
    hκ hC hD hL hM hhalf hlt hF houter hG hsq hL2estimate
  convert h using 1
  congr 2
  ring_nf

end MathLeanDirichletHeatKernelBounds.Internal.InterpolationIteration
