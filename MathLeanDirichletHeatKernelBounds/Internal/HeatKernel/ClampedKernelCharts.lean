/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ClampedKernelTime

/-! Forward and reflected normalized Hölder charts from a fixed spatial
buffer and a compact physical time window. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Metric Set

private theorem rescale_clampKernelTime_holder_on_two_ball
    {d : ℕ} {lo hi s σ upper R : ℝ} (hlohi : lo ≤ hi)
    (hs : 0 < s) (hσ : 0 < σ) (hUpper : 0 ≤ upper)
    {D : Set (Space d)} {K : Kernel d}
    (hKH : IsHolderKernelOn s σ upper (Icc lo hi ×ˢ D) K)
    (t₀ : ℝ) (x₀ : Space d) (hR : 0 < R) (hR₁ : R ≤ 1)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (hBall : ball x₀ (2 * R) ⊆ D) :
    IsHolderKernelOn s σ upper ((univ : Set ℝ) ×ˢ ball (0 : Space d) 2)
      (rescaleKernel (clampKernelTime hlohi K) s t₀ x₀ R hR O) := by
  have hC := clampKernelTime_holder hlohi hs hσ hUpper hKH
  have hScale := IsHolderKernelOn.rescale hC hs hσ hUpper t₀ x₀ R hR hR₁ O
  have hSpace (x : Space d) (hx : x ∈ ball (0 : Space d) 2) :
      spatialAffine x₀ R hR O x ∈ D := by
    apply hBall
    have hZero : spatialAffine x₀ R hR O 0 = x₀ := by simp
    have hDist := spatialAffine_dist x₀ R hR O x 0
    rw [hZero] at hDist
    apply mem_ball.mpr
    rw [hDist]
    exact (mul_lt_mul_of_pos_left (mem_ball.mp hx) hR).trans_eq (mul_comm _ _)
  intro t x y hx hy hxy
  apply hScale t x y
  · exact ⟨mem_univ _, hSpace x hx.2⟩
  · exact ⟨mem_univ _, hSpace y hy.2⟩
  · exact hxy

/-- Clamping provides fitted unit charts for the forward and reflected
kernels. The two-radius spatial buffer meets the shifted-base requirement
in the one-sided Hölder definition for the reflected kernel. -/
theorem rescale_clampKernelTime_forward_and_reverse_holder
    {d : ℕ} {lo hi s σ upper R : ℝ} (hlohi : lo ≤ hi)
    (hs : 0 < s) (hσ : 0 < σ) (hUpper : 0 ≤ upper)
    {D : Set (Space d)} {K : Kernel d}
    (hKH : IsHolderKernelOn s σ upper (Icc lo hi ×ˢ D) K)
    (t₀ a b : ℝ) (x₀ : Space d) (hR : 0 < R) (hR₁ : R ≤ 1)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (hBall : ball x₀ (2 * R) ⊆ D) :
    let Kclamp := clampKernelTime hlohi K
    IsHolderKernelOn s σ upper (cylinder s univ 1)
        (rescaleKernel Kclamp s t₀ x₀ R hR O) ∧
      IsHolderKernelOn s σ upper (cylinder s univ 1)
        (rescaleKernel (reverseKernel a b Kclamp) s t₀ x₀ R hR O) := by
  intro Kclamp
  let Kf := rescaleKernel Kclamp s t₀ x₀ R hR O
  let Kr := rescaleKernel Kclamp s (a + b - t₀) x₀ R hR O
  have hF : IsHolderKernelOn s σ upper (univ ×ˢ ball (0 : Space d) 2) Kf :=
    rescale_clampKernelTime_holder_on_two_ball hlohi hs hσ hUpper hKH t₀ x₀ hR hR₁ O hBall
  have hR' : IsHolderKernelOn s σ upper (univ ×ˢ ball (0 : Space d) 2) Kr :=
    rescale_clampKernelTime_holder_on_two_ball hlohi hs hσ hUpper hKH (a + b - t₀) x₀ hR hR₁ O hBall
  constructor
  · intro t x y hx hy hxy
    have hx' : x ∈ ball (0 : Space d) 2 := ball_subset_ball (by norm_num) hx.2.2
    have hy' : y ∈ ball (0 : Space d) 2 := ball_subset_ball (by norm_num) hy.2.2
    exact hF t x y ⟨mem_univ _, hx'⟩ ⟨mem_univ _, hy'⟩ hxy
  · have hEq : rescaleKernel (reverseKernel a b Kclamp) s t₀ x₀ R hR O =
        reverseKernel 0 0 Kr := by
      funext t x y
      simp only [reverseKernel, rescaleKernel, Kr, timeAffine_apply, zero_add, zero_sub]
      congr 2
      ring
    rw [hEq]
    intro t x y hx hy hxy τ hτ w hw
    have hShift (z : Space d) (hz : z ∈ ball (0 : Space d) 1) :
        z + w ∈ ball (0 : Space d) 2 := by
      rw [mem_ball, dist_zero_right]
      have hz' : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz
      have hw' : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
      exact (norm_add_le _ _).trans_lt (by linarith only [hz', hw'])
    exact reverseKernel_holder_restricted hR' 0 0 t τ x y w
      ⟨mem_univ _, hShift x hx.2.2⟩ ⟨mem_univ _, hShift y hy.2.2⟩ hxy hτ hw

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
