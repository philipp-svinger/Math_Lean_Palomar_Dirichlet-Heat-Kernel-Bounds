/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.SmallSlopeTangentIntersection
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RotatedCapMembership
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith

/-! Uniform graph and tangent-plane data on a compact curved boundary patch. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Metric Set
open scoped InnerProductSpace NNReal

/-- A recentered ambient graph and its tangent plane in the same height
coordinate. The differentiability error is controlled at the physical
scale where the two domains are compared. -/
structure TangentIntersectionChart {d : ℕ} (Ω : Set (Space d))
    (z : Space d) (α R C : ℝ) where
  chartNormal : Space d
  chartNormal_unit : ‖chartNormal‖ = 1
  normal : Space d
  normal_unit : ‖normal‖ = 1
  graph : Space d → ℝ
  graph_zero : graph 0 = 0
  graph_lipschitz : LipschitzOnWith (1 / 32) graph (ball 0 (4 * R))
  graph_vertical : ∀ x : Space d, ∀ t : ℝ, graph (x + t • chartNormal) = graph x
  tangent : Space d →L[ℝ] ℝ
  tangent_lipschitz : LipschitzWith (1 / 32) tangent
  normalScale : ℝ
  one_le_normalScale : 1 ≤ normalScale
  tangent_height : ∀ x : Space d,
    inner ℝ x chartNormal - tangent x = normalScale * inner ℝ x normal
  mem_iff : ∀ x ∈ ball (0 : Space d) (4 * R),
    z + x ∈ Ω ↔ graph x < inner ℝ x chartNormal
  remainder_le : ∀ x ∈ ball (0 : Space d) R,
    |graph x - tangent x| ≤ C * ‖x‖ ^ (1 + α)

variable {d : ℕ} {Ω : Set (Space d)} {z : Space d} {α R C : ℝ}

/-- The stationary expansion can use the same graph for the curved domain
and its tangent intersection. The two one-sided mismatch bounds use the
actual distance and the actual inward normal of this chart. -/
theorem TangentIntersectionChart.mismatch_bounds
    (c : TangentIntersectionChart Ω z α R C) (hR : 0 < R) :
    (∀ x ∈ ball (0 : Space d) (4 * R),
        (z + x ∈ Ω ∧ 0 < inner ℝ x c.normal) ↔
          max (c.graph x) (c.tangent x) < inner ℝ x c.chartNormal) ∧
    ∀ x ∈ ball (0 : Space d) R,
      (z + x ∈ Ω → inner ℝ x c.normal ≤ 0 →
        boundaryDistance Ω (z + x) ≤ C * ‖x‖ ^ (1 + α)) ∧
      (z + x ∉ Ω → 0 ≤ inner ℝ x c.normal →
        inner ℝ x c.normal ≤ C * ‖x‖ ^ (1 + α)) :=
  tangent_graph_intersection_mismatch_bounds hR c.one_le_normalScale Ω z
    c.chartNormal c.normal c.chartNormal_unit c.graph c.tangent c.graph_zero
    c.graph_lipschitz c.graph_vertical c.tangent_height c.mem_iff c.remainder_le

/-- The compact atlas supplies uniform physical graph and tangent-strip
bounds. The tangent normal is obtained from the nonzero graph-height
linear functional at the selected moving boundary center. -/
theorem exists_compact_patch_tangent_intersection_charts
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (E : Set (Space d)) (hE : IsCompact E) (hEfront : E ⊆ frontier Ω) :
    ∃ R C : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < C ∧
      ∀ z ∈ E, Nonempty (TangentIntersectionChart Ω z α R C) := by
  obtain ⟨a, hLipA, hDerA⟩ := compactBoundary_uniformSmallSlopeCharts
    hΩ hα hE hEfront (1 / 32) (by norm_num)
  let R := min 1 (a.radius / 16)
  let C := 1 + (a.holder : ℝ) * (2 : ℝ) ^ α
  have hR : 0 < R := lt_min one_pos (div_pos a.radius_pos (by norm_num))
  have hRSmall : R ≤ a.radius / 16 := min_le_right _ _
  have h4R : 4 * R ≤ a.radius / 2 := by linarith only [hRSmall, a.radius_pos]
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨R, C, hR, min_le_left _ _, hC, ?_⟩
  intro z hz
  obtain ⟨w, hw, y, hCoord, hBuffer, _, hCover⟩ :=
    a.moving_graph_remainder_bound hΩ hα z hz hEfront
  let c := (a.data w).chart
  let η := c.normal
  have hη : ‖η‖ = 1 := c.normal_unit
  let e := tangentNormalIsometry η hη
  let P : Space d →L[ℝ] TangentPlane η :=
    (WithLp.fstL 2 ℝ (TangentPlane η) ℝ).comp
      (e.symm : Space d →L[ℝ] WithLp 2 (TangentPlane η × ℝ))
  have hP (x : Space d) : ‖P x‖ ≤ ‖x‖ := by
    change ‖(e.symm x).fst‖ ≤ ‖x‖
    simpa only [e.symm.norm_map] using WithLp.norm_fst_le (TangentPlane η) (e.symm x)
  have hPD (x y' : Space d) : dist (P x) (P y') ≤ dist x y' := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hP (x - y')
  have hPη : P η = 0 := by
    have he : e (WithLp.toLp 2 ((0 : TangentPlane η), (1 : ℝ))) = η := by
      rw [tangentNormalIsometry_apply]
      simp [tangentNormalMap_apply]
    change (e.symm η).fst = 0
    have h := congrArg (fun q : Space d => (e.symm q).fst) he
    simpa only [e.symm_apply_apply, WithLp.toLp_fst] using h.symm
  let g (x : Space d) := c.graph (y + P x) - c.graph y
  let L := fderiv ℝ c.graph y
  let l := L.comp P
  have hY (x : Space d) (hx : x ∈ ball (0 : Space d) (4 * R)) :
      y + P x ∈ ball (0 : TangentPlane η) c.radius := by
    apply hBuffer
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact ((hP x).trans_lt (mem_ball_zero_iff.mp hx)).trans_le h4R
  have hy : y ∈ ball (0 : TangentPlane η) c.radius :=
    hBuffer (mem_ball_self (half_pos a.radius_pos))
  have hG₀ : g 0 = 0 := by simp [g]
  have hLip : LipschitzOnWith (1 / 32) c.graph (ball 0 c.radius) :=
    (a.data w).lipschitz_bound.weaken ((a.lipschitz_le w hw).trans hLipA)
  have hGLip : LipschitzOnWith (1 / 32) g (ball 0 (4 * R)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx x' hx'
    have h := hLip.dist_le_mul (y + P x) (hY x hx) (y + P x') (hY x' hx')
    rw [dist_add_left] at h
    have heq : dist (g x) (g x') = dist (c.graph (y + P x)) (c.graph (y + P x')) := by
      simp only [g, Real.dist_eq, sub_sub_sub_cancel_right]
    rw [heq]
    exact h.trans (mul_le_mul_of_nonneg_left (hPD x x') (by positivity))
  have hVertical (x : Space d) (t : ℝ) : g (x + t • η) = g x := by
    simp only [g, map_add, map_smul, hPη, smul_zero, add_zero]
  have hL : ‖L‖ ≤ (1 / 32 : ℝ) := by
    refine ((a.data w).derivative_bound y hy).trans ?_
    exact_mod_cast (a.derivative_le w hw).trans hDerA
  have hlLip : LipschitzWith (1 / 32) l := by
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    dsimp only [l, ContinuousLinearMap.comp_apply]
    calc
      ‖L (P (x - x'))‖ ≤ ‖L‖ * ‖P (x - x')‖ := L.le_opNorm _
      _ ≤ (1 / 32 : ℝ) * ‖x - x'‖ :=
        mul_le_mul hL (hP _) (norm_nonneg _) (by norm_num)
  let F : Space d →L[ℝ] ℝ := innerSL ℝ η - l
  have hF (x : Space d) : F x = inner ℝ x η - l x := by
    change inner ℝ η x - l x = _
    rw [real_inner_comm η x]
  have hFη : F η = 1 := by
    rw [hF, real_inner_self_eq_norm_sq, hη]
    simp [l, hPη]
  let v := (InnerProductSpace.toDual ℝ (Space d)).symm F
  let N := ‖v‖
  have hRep (x : Space d) : inner ℝ x v = F x := by
    exact (real_inner_comm v x).trans InnerProductSpace.toDual_symm_apply
  have hN : 1 ≤ N := by
    have he := (hRep η).trans hFη
    rw [← he]
    simpa only [N, hη, one_mul] using real_inner_le_norm η v
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let ν := N⁻¹ • v
  have hν : ‖ν‖ = 1 := by
    change ‖N⁻¹ • v‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
    exact inv_mul_cancel₀ hNpos.ne'
  have hHeight (x : Space d) : inner ℝ x η - l x = N * inner ℝ x ν := by
    rw [← hF, ← hRep, show ν = N⁻¹ • v from rfl, real_inner_smul_right,
      ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  have hSide (x : Space d) (hx : x ∈ ball (0 : Space d) (4 * R)) :
      z + x ∈ Ω ↔ g x < inner ℝ x η := by
    let p := WithLp.ofLp (e.symm x)
    have he : e (WithLp.toLp 2 p) = x := by simp [p]
    have hX : tangentNormalMap η p = x :=
      (tangentNormalIsometry_apply η hη p).symm.trans he
    have hHeight' : inner ℝ x η = p.2 := by
      rw [← hX, tangentNormalMap_inner_normal η hη]
    have hBox : w.val + tangentNormalMap η (y, c.graph y) +
        (1 : ℝ) • tangentNormalMap η (p.1, p.2) ∈ ball w.val (c.radius / 2) := by
      rw [← hCoord, one_smul, Prod.eta p, hX]
      apply hCover
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hx).trans_le (h4R.trans (by linarith [a.radius_pos]))
    have h := c.moving_orthogonal_mem_iff_of_ball y p.1 p.2 (1 : ℝ) one_pos hBox
    rw [hHeight']
    change z + x ∈ Ω ↔ c.graph (y + p.1) - c.graph y < p.2
    have hAt : w.val + tangentNormalMap c.normal (y, c.graph y) = z := hCoord.symm
    have hX' : tangentNormalMap c.normal (p.1, p.2) = x := (Prod.eta p) ▸ hX
    simpa only [hAt, one_smul, hX', inv_one, one_mul] using h
  have hCGraph (u : TangentPlane η) (hu : u ∈ ball 0 c.radius)
      (u' : TangentPlane η) (hu' : u' ∈ ball 0 c.radius) :
      ‖fderiv ℝ c.graph u - fderiv ℝ c.graph u'‖ ≤
        (a.holder : ℝ) * dist u u' ^ α :=
    ((a.data w).holder_bound u hu u' hu').trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast a.holder_le w hw) (Real.rpow_nonneg dist_nonneg _))
  have hRem (x : Space d) (hx : x ∈ ball (0 : Space d) R) :
      |g x - l x| ≤ C * ‖x‖ ^ (1 + α) := by
    by_cases hZero : P x = 0
    · simpa only [g, l, ContinuousLinearMap.comp_apply, hZero, map_zero, add_zero, sub_self,
        abs_zero] using mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg x) (1 + α))
    have hPpos : 0 < ‖P x‖ := norm_pos_iff.mpr hZero
    let T := 2 * ‖P x‖
    have hT : 0 < T := mul_pos (by norm_num) hPpos
    have hTsmall : T ≤ a.radius / 2 := by
      have hp := (hP x).trans_lt (mem_ball_zero_iff.mp hx)
      dsimp only [T]
      linarith only [hp, h4R, hR]
    have hLipRem := c.moving_tangent_remainder_smallSlope hα a.holder hCGraph y hT
      ((ball_subset_ball hTsmall).trans hBuffer)
    have hxP : P x ∈ ball (0 : TangentPlane η) T := mem_ball_zero_iff.mpr
      (by dsimp only [T]; linarith only [hPpos])
    have hDiff := hLipRem.dist_le_mul (P x) hxP 0 (mem_ball_self hT)
    rw [Real.dist_eq, dist_zero_right] at hDiff
    simp only [add_zero, map_zero, sub_self, sub_zero] at hDiff
    calc
      |g x - l x| ≤ (a.holder : ℝ) * T ^ α * ‖P x‖ := hDiff
      _ = ((a.holder : ℝ) * (2 : ℝ) ^ α) * ‖P x‖ ^ (1 + α) := by
        dsimp only [T]
        rw [Real.mul_rpow (by norm_num) (norm_nonneg _),
          Real.rpow_add hPpos, Real.rpow_one]
        ring
      _ ≤ C * ‖x‖ ^ (1 + α) :=
        mul_le_mul (le_add_of_nonneg_left zero_le_one)
          (Real.rpow_le_rpow (norm_nonneg _) (hP x) (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _) hC.le
  exact ⟨⟨η, hη, ν, hν, g, hG₀, hGLip, hVertical, l, hlLip, N, hN, hHeight, hSide, hRem⟩⟩

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing
