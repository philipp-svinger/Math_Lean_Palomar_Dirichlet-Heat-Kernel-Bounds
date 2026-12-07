/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.TranslatedBarrierObstacle
import Mathlib.Tactic.Linarith

/-! A normalized Lipschitz graph has a closed exterior cap with uniform density. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped InnerProductSpace

/-- The closed exterior cap of radius (3/16) has a uniform interior
ball at every one of its points and every smaller radius. Contract
toward the point halfway down the normal axis to place the ball. -/
theorem exists_normalized_closed_exterior_cap
    {d : ℕ} (hd : 0 < d) (H : Set (Space d)) (hH : IsOpen H)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (g : Space d → ℝ) (hZero : g 0 = 0)
    (hLip : LipschitzOnWith (1 / 32) g (ball 0 1))
    (hGraph : ∀ x ∈ ball (0 : Space d) 1, x ∈ H ↔ g x < inner ℝ x ν) :
    ∃ F : Set (Space d), IsClosed F ∧ F ⊆ closedBall 0 (31 / 128) ∧
      (∀ x ∈ F, inner ℝ x ν ≤ g x) ∧
      Hᶜ ∩ ball (0 : Space d) (1 / 8) ⊆ F ∧
      ExteriorMeasureDensity Fᶜ (1 / 32) (3 / 16) := by
  generalize hRdef : (3 / 16 : ℝ) = R
  let F := Hᶜ ∩ closedBall (0 : Space d) R
  have hR : 0 < R := by rw [← hRdef]; norm_num
  have hR₁ : R < 1 := by rw [← hRdef]; norm_num
  have hF : IsClosed F := hH.isClosed_compl.inter isClosed_closedBall
  have hFit : F ⊆ closedBall 0 (31 / 128) :=
    inter_subset_right.trans (closedBall_subset_closedBall (by rw [← hRdef]; norm_num))
  have hBelow (x : Space d) (hx : x ∈ F) : inner ℝ x ν ≤ g x := by
    have hx' : x ∈ ball (0 : Space d) 1 := closedBall_subset_ball hR₁ hx.2
    exact le_of_not_gt (fun h => hx.1 ((hGraph x hx').mpr h))
  have hNear : Hᶜ ∩ ball (0 : Space d) (1 / 8) ⊆ F :=
    inter_subset_inter_right Hᶜ
      ((ball_subset_ball (by rw [← hRdef]; norm_num)).trans ball_subset_closedBall)
  have hLip' (x y : Space d) (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
      |g x - g y| ≤ (1 / 32 : ℝ) * ‖x - y‖ := by
    have h := hLip.dist_le_mul x hx y hy
    rw [Real.dist_eq, dist_eq_norm] at h
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h
  refine ⟨F, hF, hFit, hBelow, hNear, by norm_num, hR, ?_⟩
  intro w hw r hr hrSmall
  have hwF : w ∈ F := by
    rw [frontier_compl] at hw
    exact hF.closure_eq ▸ frontier_subset_closure hw
  have hW : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hwF.2
  have hw₁ : w ∈ ball (0 : Space d) 1 := mem_ball_zero_iff.mpr (hW.trans_lt hR₁)
  generalize hθdef : r / (2 * R) = θ
  have hθ : 0 < θ := by rw [← hθdef]; positivity
  have hθ₂ : θ ≤ 1 / 2 := by
    rw [← hθdef]
    apply (div_le_iff₀ (show 0 < 2 * R by positivity)).mpr
    linarith only [hrSmall]
  have hθ₁ : 0 ≤ 1 - θ := by linarith only [hθ₂]
  have hθR : θ * R = r / 2 := by rw [← hθdef]; field_simp [hR.ne']
  let q := (1 - θ) • w - (θ * R / 2) • ν
  have hq : ‖q‖ ≤ R - θ * R / 2 := by
    dsimp only [q]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hθ₁,
      abs_of_nonneg (by positivity : 0 ≤ θ * R / 2), hν, mul_one]
    have h := mul_le_mul_of_nonneg_left hW hθ₁
    nlinarith only [h]
  have hq₁ : q ∈ ball (0 : Space d) 1 := mem_ball_zero_iff.mpr
    (hq.trans_lt (by nlinarith only [hR₁, mul_pos hθ hR]))
  have hqw : ‖q - w‖ ≤ (3 / 2 : ℝ) * θ * R := by
    have he : q - w = (-θ) • w - (θ * R / 2) • ν := by
      dsimp only [q]
      rw [sub_smul, one_smul, neg_smul]
      abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hθ,
      abs_of_nonneg (by positivity : 0 ≤ θ * R / 2), hν, mul_one]
    have h := mul_le_mul_of_nonneg_left hW hθ.le
    nlinarith only [h]
  have hGabs : |g w| ≤ R / 32 := by
    have h := hLip' w 0 hw₁ (mem_ball_self (by norm_num))
    rw [hZero, sub_zero, sub_zero] at h
    linarith only [h, hW]
  have hLowerG : - (R / 32) ≤ g w := (abs_le.mp hGabs).1
  have hGq : g w - g q ≤ (3 / 64 : ℝ) * θ * R := by
    have h := (le_abs_self (g w - g q)).trans (hLip' w q hw₁ hq₁)
    rw [norm_sub_rev w q] at h
    nlinarith only [h, hqw]
  have hHeight : inner ℝ q ν = (1 - θ) * inner ℝ w ν - θ * R / 2 := by
    dsimp only [q]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν]
    ring
  have hGap : inner ℝ q ν - g q ≤ - (1 / 4 : ℝ) * θ * R := by
    have h := mul_le_mul_of_nonneg_left (hBelow w hwF) hθ₁
    have h' := mul_le_mul_of_nonneg_left hLowerG hθ.le
    rw [hHeight]
    nlinarith only [h, h', hGq, mul_pos hθ hR]
  have hBall : ball q (r / 32) ⊆ F ∩ ball w r := by
    intro y hy
    have hYq : ‖y - q‖ < r / 32 := by simpa only [mem_ball, dist_eq_norm] using hy
    have hEq : r / 32 = θ * R / 16 := by rw [hθR]; ring
    rw [hEq] at hYq
    have hYn : ‖y‖ ≤ R := by
      have h := norm_sub_norm_le y q
      nlinarith only [h, hq, hYq, mul_pos hθ hR]
    have hy₁ : y ∈ ball (0 : Space d) 1 := mem_ball_zero_iff.mpr (hYn.trans_lt hR₁)
    have hGy : g q - g y ≤ (1 / 32 : ℝ) * ‖y - q‖ := by
      rw [norm_sub_rev y q]
      exact (le_abs_self _).trans (hLip' q y hq₁ hy₁)
    have hYheight : inner ℝ y ν - inner ℝ q ν ≤ ‖y - q‖ := by
      rw [← inner_sub_left]
      simpa only [hν, mul_one] using real_inner_le_norm (y - q) ν
    have hyH : y ∉ H := by
      intro hyH
      have h := (hGraph y hy₁).mp hyH
      nlinarith only [hGap, hGy, hYheight, hYq, h, mul_pos hθ hR]
    refine ⟨⟨hyH, mem_closedBall_zero_iff.mpr hYn⟩, mem_ball.mpr ?_⟩
    have h := dist_triangle y q w
    rw [dist_eq_norm y q, dist_eq_norm q w] at h
    nlinarith only [h, hYq, hqw, hθR, mul_pos hθ hR]
  have hRadius : 0 < r / 32 := by positivity
  rw [compl_compl]
  calc
    (volume : Measure (Space d)) (ball 0 (1 / 32 * r)) =
        (volume : Measure (Space d)) (ball q (r / 32)) := by
      rw [show (1 / 32 : ℝ) * r = r / 32 by ring,
        ball_volume_eq_radius_pow hd 0 hRadius, ball_volume_eq_radius_pow hd q hRadius]
    _ ≤ _ := measure_mono hBall

end MathLeanDirichletHeatKernelBounds.Internal
