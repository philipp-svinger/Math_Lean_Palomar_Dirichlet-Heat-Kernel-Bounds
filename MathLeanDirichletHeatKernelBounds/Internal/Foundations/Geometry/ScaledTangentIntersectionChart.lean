/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactTangentIntersectionCharts
import Mathlib.Tactic.FieldSimp

/-! Small-slope data for the dilated curved and tangent intersection. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set
open scoped InnerProductSpace NNReal

/-- A centered small-slope epigraph has the origin on its actual frontier. -/
theorem origin_mem_frontier_of_normalized_small_slope_graph
    {d : ℕ} (H : Set (Space d)) (hH : IsOpen H) (η : Space d) (hη : ‖η‖ = 1)
    (g : Space d → ℝ) (hg₀ : g 0 = 0)
    (hg : LipschitzOnWith (1 / 32) g (ball 0 1))
    (hSide : ∀ x ∈ ball (0 : Space d) 1, x ∈ H ↔ g x < inner ℝ x η) :
    (0 : Space d) ∈ frontier H := by
  rw [hH.frontier_eq]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min (1 / 2 : ℝ) (ε / 2)
    have ht : 0 < t := lt_min (by norm_num) (half_pos hε)
    have ht₁ : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htε : t < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    let y := t • η
    have hyNorm : ‖y‖ = t := by rw [show y = _ from rfl, norm_smul,
      Real.norm_of_nonneg ht.le, hη, mul_one]
    have hy : y ∈ ball (0 : Space d) 1 := mem_ball_zero_iff.mpr (hyNorm.trans_lt ht₁)
    have hgy := hg.dist_le_mul y hy 0 (mem_ball_self one_pos)
    rw [Real.dist_eq, hg₀, sub_zero, dist_zero_right, hyNorm,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hgy
    have hyHeight : inner ℝ y η = t := by
      rw [show y = _ from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq, hη]
      ring
    have hyIn : y ∈ H := (hSide y hy).mpr (by
      rw [hyHeight]
      linarith only [(le_abs_self (g y)).trans hgy, ht])
    refine ⟨y, hyIn, ?_⟩
    rw [dist_comm, dist_zero_right, hyNorm]
    exact htε
  · intro h
    have h0 := (hSide 0 (mem_ball_self one_pos)).mp h
    simp only [hg₀, inner_zero_left, lt_self_iff_false] at h0

namespace DomainClosing

/-- The tangent intersection remains a normalized small-slope graph on
every rescaled ball fitting within the common chart. -/
theorem TangentIntersectionChart.rescaled_intersection_graph
    {d : ℕ} {Ω : Set (Space d)} {z : Space d} {α R₀ C r R : ℝ}
    (c : TangentIntersectionChart Ω z α R₀ C) (hR₀ : 0 < R₀)
    (hr : 0 < r) (hR : 0 < R) (hFit : r * R ≤ 4 * R₀) :
    ∃ g : Space d → ℝ, g 0 = 0 ∧ LipschitzOnWith (1 / 32) g (ball 0 1) ∧
      ∀ x ∈ ball (0 : Space d) 1,
        (z + r • (R • x) ∈ Ω ∧ 0 < inner ℝ (R • x) c.normal) ↔
          g x < inner ℝ x c.chartNormal := by
  let S := r * R
  have hS : 0 < S := mul_pos hr hR
  let G (x : Space d) := max (c.graph x) (c.tangent x)
  let g (x : Space d) := S⁻¹ * G (S • x)
  have hG : LipschitzOnWith (1 / 32) G (ball 0 (4 * R₀)) :=
    lipschitzOnWith_max_of_same_bound c.graph_lipschitz c.tangent_lipschitz.lipschitzOnWith
  have hMem (x : Space d) (hx : x ∈ ball 0 1) : S • x ∈ ball (0 : Space d) (4 * R₀) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hS.le]
    exact (mul_lt_of_lt_one_right hS (mem_ball_zero_iff.mp hx)).trans_le hFit
  refine ⟨g, by simp [g, G, c.graph_zero], ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hG.dist_le_mul (S • x) (hMem x hx) (S • y) (hMem y hy)
    have hDist : dist (S • x) (S • y) = S * dist x y := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hS.le, dist_eq_norm]
    have hgDist : dist (g x) (g y) = S⁻¹ * dist (G (S • x)) (G (S • y)) := by
      simp only [g, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hS)]
    rw [hDist] at h
    rw [hgDist]
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hS.le)).trans_eq ?_
    calc
      _ = (S⁻¹ * S) * (↑(1 / 32 : ℝ≥0) * dist x y) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hS.ne', one_mul]
  · intro x hx
    have hPos : 0 < inner ℝ (R • x) c.normal ↔ 0 < inner ℝ (S • x) c.normal := by
      calc
        0 < inner ℝ (R • x) c.normal ↔ 0 < r * inner ℝ (R • x) c.normal :=
          (mul_pos_iff_of_pos_left hr).symm
        _ ↔ 0 < inner ℝ (S • x) c.normal := by
          rw [show S • x = r • (R • x) from mul_smul r R x,
            real_inner_smul_left (R • x) c.normal r]
    have he := (c.mismatch_bounds hR₀).1 _ (hMem x hx)
    rw [hPos, ← mul_smul]
    refine he.trans ?_
    change G (S • x) < inner ℝ (S • x) c.chartNormal ↔ S⁻¹ * G (S • x) < _
    rw [real_inner_smul_left]
    exact (inv_mul_lt_iff₀ hS).symm

end DomainClosing
end MathLeanDirichletHeatKernelBounds.Internal
