/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactTangentIntersectionCharts
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.NearestFrontierInwardNormal
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The normal supplied by the tangent expansion agrees with the actual
nearest-boundary direction. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Filter Metric Set
open scoped InnerProductSpace Topology

/-- For the exact tangent chart used in the expansion, a minimizing
frontier point determines the inward segment of length equal to depth. -/
theorem TangentIntersectionChart.eq_add_boundaryDistance_smul_of_nearest
    {d : ℕ} {Ω : Set (Space d)} {z x : Space d} {α R C : ℝ}
    (c : TangentIntersectionChart Ω z α R C)
    (hR : 0 < R) (hα : 0 < α)
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) (hx : x ∈ Ω)
    (hDist : boundaryDistance Ω x = dist x z) :
    x = z + boundaryDistance Ω x • c.normal := by
  let ρ (y : Space d) := c.graph (y - z) - inner ℝ (y - z) c.chartNormal
  let L : Space d →L[ℝ] ℝ := (-c.normalScale) • innerSL ℝ c.normal
  have hρ₀ : ρ z = 0 := by simp [ρ, c.graph_zero]
  have hScale : 0 < c.normalScale := zero_lt_one.trans_le c.one_le_normalScale
  have hL (y : Space d) : L y = -c.normalScale * inner ℝ y c.normal := by
    simp only [L, _root_.smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm]
  have hDeriv : HasFDerivAt ρ L z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hLim : Tendsto (fun q : Space d => C * ‖q‖ ^ α) (𝓝 0) (𝓝 0) := by
      have h := (continuous_norm.continuousAt (x := (0 : Space d))).tendsto
      rw [norm_zero] at h
      simpa only [mul_zero] using (h.rpow_const_nhds_zero hα).const_mul C
    filter_upwards [ball_mem_nhds (0 : Space d) hR, hLim.eventually_lt_const hε] with y hy hyε
    have hEq : ρ (z + y) - ρ z - L y = c.graph y - c.tangent y := by
      have hh := c.tangent_height y
      rw [hρ₀, sub_zero, hL]
      dsimp only [ρ]
      rw [add_sub_cancel_left]
      linarith only [hh]
    rw [hEq, Real.norm_eq_abs]
    calc
      _ ≤ C * ‖y‖ ^ (1 + α) := c.remainder_le y hy
      _ = (C * ‖y‖ ^ α) * ‖y‖ := by
        rw [Real.rpow_add' (norm_nonneg _) ((by linarith : 0 < 1 + α).ne'),
          Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hyε.le (norm_nonneg _)
  have hSide (y : Space d) (hy : y ∈ ball z R) : y ∈ Ω ↔ ρ y < 0 := by
    have hy₀ : y - z ∈ ball (0 : Space d) (4 * R) :=
      mem_ball_zero_iff.mpr ((show ‖y - z‖ < R by simpa only [mem_ball, dist_eq_norm] using
        hy).trans_le
        (by linarith only [hR]))
    have hh := c.mem_iff (y - z) hy₀
    rw [add_sub_cancel] at hh
    exact hh.trans (by dsimp only [ρ]; rw [sub_neg])
  refine eq_add_boundaryDistance_smul_of_nearest_frontier hΩ hΩc x z hx hDist
    ρ hρ₀ hDeriv.differentiableAt R hR hSide c.normal c.normal_unit ?_ ?_
  · rw [hDeriv.fderiv, hL, real_inner_self_eq_norm_sq, c.normal_unit, one_pow, mul_one]
    exact neg_neg_of_pos hScale
  · intro y
    rw [hDeriv.fderiv, hL, real_inner_comm c.normal y, mul_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left (neg_ne_zero.mpr hScale.ne')⟩

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing
