/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import Mathlib.Tactic.Linarith

/-! A tangent intersection shares the graph coordinates of the curved domain. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set
open scoped InnerProductSpace NNReal

/-- Two small-slope epigraphs in the same height coordinate intersect in
the epigraph of their pointwise maximum, with the same slope bound. -/
theorem lipschitzOnWith_max_of_same_bound {X : Type*} [PseudoMetricSpace X]
    {k : ℝ≥0} {U : Set X} {g l : X → ℝ}
    (hg : LipschitzOnWith k g U) (hl : LipschitzOnWith k l U) :
    LipschitzOnWith k (fun x => max (g x) (l x)) U := by
  have h := lipschitzWith_max.comp_lipschitzOnWith (hg.prodMk hl)
  simpa only [max_self, one_mul, Function.comp_def] using h

/-- In common graph coordinates the deviation from the tangent plane
bounds both mismatches. On the curved-interior side the estimate uses
an actual nearby point of the curved exterior. On the opposite side
it bounds the positive inward normal height itself. -/
theorem tangent_graph_intersection_mismatch_bounds
    {d : ℕ} {α R C a : ℝ} (hR : 0 < R) (ha : 1 ≤ a)
    (Ω : Set (Space d)) (z η ν : Space d) (hη : ‖η‖ = 1)
    (g l : Space d → ℝ) (hg₀ : g 0 = 0)
    (hgLip : LipschitzOnWith (1 / 32) g (ball 0 (4 * R)))
    (hVertical : ∀ x : Space d, ∀ t : ℝ, g (x + t • η) = g x)
    (hPlane : ∀ x : Space d, inner ℝ x η - l x = a * inner ℝ x ν)
    (hSide : ∀ x ∈ ball (0 : Space d) (4 * R), z + x ∈ Ω ↔ g x < inner ℝ x η)
    (hRem : ∀ x ∈ ball (0 : Space d) R, |g x - l x| ≤ C * ‖x‖ ^ (1 + α)) :
    (∀ x ∈ ball (0 : Space d) (4 * R),
      (z + x ∈ Ω ∧ 0 < inner ℝ x ν) ↔ max (g x) (l x) < inner ℝ x η) ∧
    ∀ x ∈ ball (0 : Space d) R,
      (z + x ∈ Ω → inner ℝ x ν ≤ 0 →
        boundaryDistance Ω (z + x) ≤ C * ‖x‖ ^ (1 + α)) ∧
      (z + x ∉ Ω → 0 ≤ inner ℝ x ν →
        inner ℝ x ν ≤ C * ‖x‖ ^ (1 + α)) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hPlanePos (x : Space d) : 0 < inner ℝ x ν ↔ l x < inner ℝ x η := by
    calc
      0 < inner ℝ x ν ↔ 0 < a * inner ℝ x ν := (mul_pos_iff_of_pos_left ha₀).symm
      _ ↔ 0 < inner ℝ x η - l x := by rw [hPlane]
      _ ↔ l x < inner ℝ x η := sub_pos
  refine ⟨fun x hx => by rw [hSide x hx, hPlanePos x, max_lt_iff], ?_⟩
  intro x hx
  have hXR : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hR₄ : R ≤ 4 * R := by linarith only [hR]
  have hx₄ : x ∈ ball (0 : Space d) (4 * R) := ball_subset_ball hR₄ hx
  have hGap := hRem x hx
  constructor
  · intro hxΩ hxΝ
    have hIn := (hSide x hx₄).mp hxΩ
    have hNonpos := mul_nonpos_of_nonneg_of_nonpos ha₀.le hxΝ
    have hL : inner ℝ x η ≤ l x := sub_nonpos.mp ((hPlane x).trans_le hNonpos)
    let q := x + (g x - inner ℝ x η) • η
    have hQdist : dist q x = inner ℝ x η - g x := by
      rw [dist_eq_norm, show q = _ from rfl, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hIn), hη, mul_one, neg_sub]
    have hGnorm : |g x| ≤ (1 / 32 : ℝ) * ‖x‖ := by
      have h := hgLip.dist_le_mul x hx₄ 0 (mem_ball_self (by positivity))
      rw [Real.dist_eq, hg₀, sub_zero, dist_zero_right] at h
      simpa only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one] using h
    have hHeight : inner ℝ x η ≤ ‖x‖ := by
      simpa only [hη, mul_one] using real_inner_le_norm x η
    have hQ₄ : q ∈ ball (0 : Space d) (4 * R) := by
      apply mem_ball.mpr
      rw [dist_zero_right]
      have h := dist_triangle q x (0 : Space d)
      rw [hQdist, dist_zero_right, dist_zero_right] at h
      linarith only [h, hHeight, (abs_le.mp hGnorm).1, hXR, hR]
    have hQheight : inner ℝ q η = g x := by
      rw [show q = _ from rfl, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hη]
      ring
    have hQg : g q = g x := hVertical x _
    have hOut : z + q ∈ Ωᶜ := by
      intro hzq
      have h := (hSide q hQ₄).mp hzq
      rw [hQheight, hQg] at h
      exact (lt_irrefl _ h)
    have hDepth : boundaryDistance Ω (z + x) ≤ dist (z + x) (z + q) :=
      infDist_le_dist_of_mem hOut
    rw [dist_add_left, dist_comm x q, hQdist] at hDepth
    have hAbs : l x - g x ≤ |g x - l x| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact hDepth.trans ((sub_le_sub_right hL _).trans (hAbs.trans hGap))
  · intro hxΩ hxΝ
    have hOuter : inner ℝ x η ≤ g x :=
      le_of_not_gt (fun h => hxΩ ((hSide x hx₄).mpr h))
    calc
      inner ℝ x ν ≤ a * inner ℝ x ν := le_mul_of_one_le_left hxΝ ha
      _ = inner ℝ x η - l x := (hPlane x).symm
      _ ≤ g x - l x := sub_le_sub_right hOuter _
      _ ≤ |g x - l x| := le_abs_self _
      _ ≤ _ := hGap

end MathLeanDirichletHeatKernelBounds.Internal
