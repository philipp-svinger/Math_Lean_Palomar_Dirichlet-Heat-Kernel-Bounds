/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.TangentIntersectionNearestNormal
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Uniform inward normal and donor-ball geometry for the Hopf proof. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace

private theorem tangent_chart_closed_normal_ball_inside
    {d : ℕ} {Ω : Set (Space d)} {z : Space d} {α A C : ℝ}
    (c : TangentIntersectionChart Ω z α A C) (hA : 0 < A)
    (hC : 0 ≤ C) (hα : 0 < α) {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (hSize : m + ρ < A) (hSmall : C * (m + ρ) ^ (1 + α) < m - ρ) :
    closedBall (z + m • c.normal) ρ ⊆ Ω := by
  intro x hx
  let v := x - z
  let w := x - (z + m • c.normal)
  have hv : v = m • c.normal + w := by dsimp only [v, w]; abel
  have hw : ‖w‖ ≤ ρ := by simpa only [w, mem_closedBall, dist_eq_norm] using hx
  have hNorm : ‖m • c.normal‖ = m := by
    rw [norm_smul, c.normal_unit, mul_one, Real.norm_eq_abs, abs_of_pos hm]
  have hvNorm : ‖v‖ ≤ m + ρ := by
    rw [hv]
    exact (norm_add_le _ _).trans (add_le_add hNorm.le hw)
  have hInnerW : -ρ ≤ inner ℝ w c.normal := by
    have h := abs_real_inner_le_norm w c.normal
    rw [c.normal_unit, mul_one] at h
    linarith only [(abs_le.mp (h.trans hw)).1]
  have hInner : m - ρ ≤ inner ℝ v c.normal := by
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      c.normal_unit, one_pow, mul_one]
    linarith only [hInnerW]
  have hInner₀ : 0 ≤ inner ℝ v c.normal :=
    (le_of_lt (lt_of_le_of_lt
      (mul_nonneg hC (Real.rpow_nonneg (by positivity) _)) hSmall)).trans hInner
  have hvA : v ∈ ball (0 : Space d) A := mem_ball_zero_iff.mpr (hvNorm.trans_lt hSize)
  by_contra hxΩ
  have hxEq : z + v = x := by dsimp only [v]; abel
  have hMismatch := ((c.mismatch_bounds hA).2 v hvA).2 (hxEq ▸ hxΩ) hInner₀
  have hRpow : ‖v‖ ^ (1 + α) ≤ (m + ρ) ^ (1 + α) :=
    Real.rpow_le_rpow (norm_nonneg _) hvNorm (by positivity)
  exact (not_lt_of_ge (hInner.trans (hMismatch.trans
    (mul_le_mul_of_nonneg_left hRpow hC)))) hSmall

private theorem boundaryDistance_least_of_closed_ball_inside
    {d : ℕ} {Ω : Set (Space d)} (hΩc : Ωᶜ.Nonempty)
    {y x : Space d} {r ρ : ℝ} (hInside : closedBall y ρ ⊆ Ω)
    (hx : x ∈ closedBall y r) : ρ - r ≤ boundaryDistance Ω x := by
  apply (le_infDist hΩc).2
  intro z hz
  have hzDist : ρ < dist z y := by
    by_contra! h
    exact hz (hInside (mem_closedBall.mpr h))
  have hTriangle := dist_triangle z x y
  have hxDist := mem_closedBall.mp hx
  rw [dist_comm z x] at hTriangle
  linarith only [hzDist, hTriangle, hxDist]

/-- Inward normal segments give donor balls centered four radii from each boundary point. A larger
closed ball stays inside the domain, giving a uniform positive depth on the donor balls. -/
theorem hopf_compact_patch_inward_donor_chart_exists
    {d : ℕ} {α : ℝ} {Ω E : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α) (hΩc : Ωᶜ.Nonempty)
    (hE : IsCompact E) (hFront : E ⊆ frontier Ω) :
    ∃ A C R₀ : ℝ, 0 < A ∧ 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 64 ∧
      ∀ z ∈ E, ∃ c : TangentIntersectionChart Ω z α A C,
        (∀ x ∈ Ω, boundaryDistance Ω x = dist x z → x = z + boundaryDistance Ω x • c.normal) ∧
        ∀ R : ℝ, 0 < R → R ≤ R₀ →
          let y := z + (4 * R) • c.normal
          R ≤ A ∧ C * R ^ α ≤ 1 / 4 ∧ dist y z = 4 * R ∧
          closedBall y (5 * R / 2) ⊆ Ω ∧
          (∀ x ∈ closedBall y R, 3 * R / 2 ≤ boundaryDistance Ω x) ∧
          closedBall (z + R • c.normal) (R / 2) ⊆ Ω ∧
          R / 2 ≤ boundaryDistance Ω (z + R • c.normal) := by
  obtain ⟨A, C, hA, _, hC, hChart⟩ :=
    exists_compact_patch_tangent_intersection_charts hΩ hα E hE hFront
  let f : ℝ → ℝ := fun r => (C * (7 : ℝ) ^ (1 + α)) * r ^ α
  have hLim : Tendsto f (𝓝 0) (𝓝 0) := by
    simpa only [f, id_eq, mul_zero] using
      ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).rpow_const_nhds_zero hα).const_mul
        (C * (7 : ℝ) ^ (1 + α))
  obtain ⟨δ, hδ, hDelta⟩ := Metric.mem_nhds_iff.mp (hLim.eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 4))
  let R₀ := min (1 / 64 : ℝ) (min (A / 8) (δ / 2))
  have hR₀ : 0 < R₀ := lt_min (by norm_num) (lt_min (by positivity) (half_pos hδ))
  refine ⟨A, C, R₀, hA, hC, hR₀, min_le_left _ _, ?_⟩
  intro z hz
  obtain ⟨c⟩ := hChart z hz
  refine ⟨c, ?_, ?_⟩
  · intro x hx hDist
    exact c.eq_add_boundaryDistance_smul_of_nearest hA hα hΩ.1 hΩc hx hDist
  intro R hR hRle y
  have hRA : R ≤ A / 8 := hRle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRδ : R ≤ δ / 2 := hRle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h7R : 7 * R < A := by linarith only [hRA, hA]
  have hF : f R < 1 / 4 := hDelta (mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs, abs_of_pos hR]
    linarith only [hRδ, hδ]))
  have hScale : C * (7 * R) ^ (1 + α) = f R * R := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7) hR.le, Real.rpow_add hR, Real.rpow_one]
    dsimp only [f]
    ring
  have hSmall : C * (7 * R) ^ (1 + α) < R / 4 := by
    rw [hScale, div_eq_mul_one_div, mul_comm R]
    exact mul_lt_mul_of_pos_right hF hR
  have hInside (m ρ : ℝ) (hm : 0 < m) (hρ : 0 ≤ ρ)
      (hSize : m + ρ ≤ 7 * R) (hMargin : R / 4 ≤ m - ρ) :
      closedBall (z + m • c.normal) ρ ⊆ Ω := by
    apply tangent_chart_closed_normal_ball_inside c hA hC.le hα hm hρ (hSize.trans_lt h7R)
    have hPow := Real.rpow_le_rpow (add_nonneg hm.le hρ) hSize (by positivity : 0 ≤ 1 + α)
    exact ((mul_le_mul_of_nonneg_left hPow hC.le).trans_lt hSmall).trans_le hMargin
  have hDonor : closedBall y (5 * R / 2) ⊆ Ω :=
    hInside (4 * R) (5 * R / 2) (by positivity) (by positivity) (by linarith only [hR])
      (by linarith only [hR])
  have hNear : closedBall (z + R • c.normal) (R / 2) ⊆ Ω :=
    hInside R (R / 2) hR (half_pos hR).le (by linarith only [hR]) (by linarith only [hR])
  have hCR : C * R ^ α ≤ 1 / 4 := by
    have h7 : 1 ≤ (7 : ℝ) ^ (1 + α) := Real.one_le_rpow (by norm_num) (by positivity)
    have hLo := mul_le_mul_of_nonneg_left h7 (mul_nonneg hC.le (Real.rpow_nonneg hR.le α))
    rw [mul_one, show C * R ^ α * (7 : ℝ) ^ (1 + α) = f R by dsimp only [f]; ring] at hLo
    exact hLo.trans hF.le
  refine ⟨by linarith only [hRA, hA], hCR, ?_, hDonor, ?_, hNear, ?_⟩
  · change dist (z + (4 * R) • c.normal) z = 4 * R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, c.normal_unit, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  · intro x hx
    have h := boundaryDistance_least_of_closed_ball_inside hΩc hDonor hx
    linarith only [h]
  · have hz : z + R • c.normal ∈ closedBall (z + R • c.normal) (0 : ℝ) :=
      mem_closedBall_self le_rfl
    simpa only [sub_zero] using boundaryDistance_least_of_closed_ball_inside hΩc hNear hz

/-- The common-radius donor geometry, stated using its inward unit normal. -/
theorem hopf_compact_patch_inward_donor_balls_exists
    {d : ℕ} {α : ℝ} {Ω E : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α) (hΩc : Ωᶜ.Nonempty)
    (hE : IsCompact E) (hFront : E ⊆ frontier Ω) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ 1 / 64 ∧
      ∀ z ∈ E, ∃ ν : Space d, ‖ν‖ = 1 ∧
        (∀ x ∈ Ω, boundaryDistance Ω x = dist x z → x = z + boundaryDistance Ω x • ν) ∧
        ∀ R : ℝ, 0 < R → R ≤ R₀ →
          let y := z + (4 * R) • ν
          dist y z = 4 * R ∧
          closedBall y (5 * R / 2) ⊆ Ω ∧
          (∀ x ∈ closedBall y R, 3 * R / 2 ≤ boundaryDistance Ω x) ∧
          closedBall (z + R • ν) (R / 2) ⊆ Ω ∧
          R / 2 ≤ boundaryDistance Ω (z + R • ν) := by
  obtain ⟨A, C, R₀, _, _, hR₀, hRBound, hCharts⟩ :=
    hopf_compact_patch_inward_donor_chart_exists hΩ hα hΩc hE hFront
  refine ⟨R₀, hR₀, hRBound, ?_⟩
  intro z hz
  obtain ⟨c, hn, h⟩ := hCharts z hz
  exact ⟨c.normal, c.normal_unit, hn, fun R hR hRle => (h R hR hRle).2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

end
