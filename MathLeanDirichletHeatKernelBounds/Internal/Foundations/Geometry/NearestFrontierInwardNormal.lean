/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainCharts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An interior closest segment points along the inward normal. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter Metric Set
open scoped InnerProductSpace Topology

private theorem defining_derivative_eq_normal_inner
    {d : ℕ} (L : Space d →L[ℝ] ℝ) (ν : Space d) (hν : ‖ν‖ = 1)
    (hKer : ∀ v : Space d, inner ℝ ν v = 0 ↔ L v = 0) (v : Space d) :
    L v = L ν * inner ℝ ν v := by
  have hOrth : inner ℝ ν (v - inner ℝ ν v • ν) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
    simp only [one_pow, mul_one, sub_self]
  have h := (hKer _).mp hOrth
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  exact h.trans (mul_comm _ _)

private theorem direction_mem_posTangentConeAt_ball
    {d : ℕ} (x z v : Space d) (h : 0 < inner ℝ v (x - z)) :
    v ∈ posTangentConeAt (ball x (dist x z)) z := by
  let m := inner ℝ v (x - z)
  have hm : 0 < m := h
  let a := m / (1 + ‖v‖ ^ 2)
  have ha : 0 < a := div_pos hm (by positivity)
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have htSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < a := nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have hEventually : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • v ∈ ball x (dist x z) := by
    filter_upwards [htPos, htSmall] with t ht htA
    have htBound : t * ‖v‖ ^ 2 < m := by
      have h := (lt_div_iff₀ (by positivity : 0 < 1 + ‖v‖ ^ 2)).mp htA
      nlinarith only [h, ht]
    have hNorm : ‖z + t • v - x‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 - 2 * (t * m) + ‖x - z‖ ^ 2 := by
      rw [show z + t • v - x = t • v - (x - z) by abel, norm_sub_sq_real, real_inner_smul_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      dsimp [m]
      ring
    have hStep : t * (t * ‖v‖ ^ 2) < t * m := mul_lt_mul_of_pos_left htBound ht
    have hSmall : ‖z + t • v - x‖ ^ 2 < ‖x - z‖ ^ 2 := by
      rw [hNorm]
      nlinarith only [hStep, mul_pos ht hm]
    exact mem_ball.mpr (by
      rw [dist_eq_norm, dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSmall)
  exact mem_posTangentConeAt_of_frequently_mem hEventually.frequently

private theorem unit_eq_of_inner_sign
    {d : ℕ} (w ν : Space d) (hw : ‖w‖ = 1) (hν : ‖ν‖ = 1)
    (h : ∀ v : Space d, 0 < inner ℝ w v → 0 ≤ inner ℝ ν v) :
    w = ν := by
  by_contra hne
  have hD : 0 < ‖w - ν‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, hw, hν] at hD
  have hPos : 0 < inner ℝ w (w - ν) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hw]
    linarith only [hD]
  have hN := h (w - ν) hPos
  rw [inner_sub_right, real_inner_comm w ν, real_inner_self_eq_norm_sq, hν] at hN
  linarith only [hD, hN]

/-- For the inward normal of any differentiable local defining function,
a nearest boundary point lies on the inward normal segment to the given
interior point, with exactly the distance as its length. -/
theorem eq_add_boundaryDistance_smul_of_nearest_frontier
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (x z : Space d) (hx : x ∈ Ω) (hd : boundaryDistance Ω x = dist x z)
    (ρ : Space d → ℝ) (hρ₀ : ρ z = 0) (hρ : DifferentiableAt ℝ ρ z)
    (R : ℝ) (hR : 0 < R) (hSide : ∀ p ∈ ball z R, p ∈ Ω ↔ ρ p < 0)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (hIn : fderiv ℝ ρ z ν < 0)
    (hKer : ∀ v : Space d, inner ℝ ν v = 0 ↔ fderiv ℝ ρ z v = 0) :
    x = z + boundaryDistance Ω x • ν := by
  let P := x - z
  have hDist : boundaryDistance Ω x = ‖P‖ := hd.trans (dist_eq_norm _ _)
  have hPPos : 0 < ‖P‖ := hDist ▸ boundaryDistance_pos hΩ hΩc hx
  let w := ‖P‖⁻¹ • P
  have hw : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPPos), inv_mul_cancel₀ hPPos.ne']
  have hwP : ‖P‖ • w = P := by
    simp only [w, smul_smul, mul_inv_cancel₀ hPPos.ne', one_smul]
  let U := ball x (dist x z)
  have hU : U ⊆ Ω := by
    change ball x (dist x z) ⊆ Ω
    rw [← hd]
    exact ball_boundaryDistance_subset hx hΩ hΩc
  have hLocal : IsLocalMaxOn ρ U z := by
    have hBall : ∀ᶠ y in 𝓝[U] z, y ∈ ball z R :=
      nhdsWithin_le_nhds (ball_mem_nhds _ hR)
    have hInU : ∀ᶠ y in 𝓝[U] z, y ∈ U := self_mem_nhdsWithin
    filter_upwards [hBall, hInU] with y hy hU'
    rw [hρ₀]
    exact ((hSide y hy).mp (hU hU')).le
  have hSign (v : Space d) (hv : 0 < inner ℝ w v) : 0 ≤ inner ℝ ν v := by
    have hPos : 0 < inner ℝ v (x - z) := by
      change 0 < inner ℝ v P
      rw [← hwP, real_inner_smul_right, real_inner_comm w v]
      exact mul_pos hPPos hv
    have hTan : v ∈ posTangentConeAt U z := direction_mem_posTangentConeAt_ball x z v hPos
    have hD := hLocal.hasFDerivWithinAt_nonpos hρ.hasFDerivAt.hasFDerivWithinAt hTan
    rw [defining_derivative_eq_normal_inner (fderiv ℝ ρ z) ν hν hKer] at hD
    exact nonneg_of_mul_nonpos_right hD hIn
  have hwν := unit_eq_of_inner_sign w ν hw hν hSign
  have hP : x - z = boundaryDistance Ω x • ν := by
    simpa only [hDist, hwν] using hwP.symm
  exact (sub_eq_iff_eq_add.mp hP).trans (add_comm _ _)

/-- Choose one inward unit normal at each frontier point of the fixed
domain. Every nearest segment from an interior point has this orientation. -/
theorem exists_inward_normal_field_eq_add_of_nearest_frontier
    {d : ℕ} {Ω : Set (Space d)} {α : ℝ}
    (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ ν : Space d → Space d, ∀ z ∈ frontier Ω, ‖ν z‖ = 1 ∧
      ∀ x ∈ Ω, boundaryDistance Ω x = dist x z → x = z + boundaryDistance Ω x • ν z := by
  classical
  have hNormal (z : Space d) (hz : z ∈ frontier Ω) :
      ∃ ν : Space d, ‖ν‖ = 1 ∧
        ∀ x ∈ Ω, boundaryDistance Ω x = dist x z → x = z + boundaryDistance Ω x • ν := by
    obtain ⟨R, hR, ρ, _, hρ₀, hRegular, hSide, hDiff⟩ :=
      IsC1AlphaDomain.exists_local_defining_data hΩ z hz
    obtain ⟨ν, hν, hIn, hKer⟩ := exists_oriented_normal ρ z hRegular
    exact ⟨ν, hν, fun x hx hd => eq_add_boundaryDistance_smul_of_nearest_frontier
      hΩ.1 hΩc x z hx hd ρ hρ₀ hDiff.hasFDerivAt.differentiableAt R hR hSide ν hν hIn hKer⟩
  refine ⟨fun z => if hz : z ∈ frontier Ω then Classical.choose (hNormal z hz) else 0, ?_⟩
  intro z hz
  simpa only [dite_eq_left hz] using Classical.choose_spec (hNormal z hz)

end MathLeanDirichletHeatKernelBounds.Internal
