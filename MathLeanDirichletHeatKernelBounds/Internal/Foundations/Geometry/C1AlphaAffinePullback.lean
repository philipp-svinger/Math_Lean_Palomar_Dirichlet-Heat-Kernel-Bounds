/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainClosing

/-! Regular defining functions in the normalized affine coordinates. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds

open Metric Set
open scoped ENNReal NNReal

/-- Positive dilations, translations, and orthogonal maps preserve the exact
local defining-function condition and the connectedness of the domain. -/
theorem IsC1AlphaDomain.preimage_spatialAffine
    {d : ℕ} {α : ℝ} (hα : 0 ≤ α) {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsC1AlphaDomain α (Internal.spatialAffine x₀ R hR O ⁻¹' Ω) := by
  let F := Internal.spatialAffine x₀ R hR O
  refine ⟨F.isOpen_preimage.mpr hΩ.1, F.isConnected_preimage.mpr hΩ.2.1, ?_⟩
  intro x hx
  rw [← F.preimage_frontier] at hx
  obtain ⟨r, hr, ρ, hρC, hρ₀, hρReg, ⟨C, hC⟩, hSide⟩ := hΩ.2.2 (F x) hx
  have hFit : MapsTo F (ball x (r / R)) (ball (F x) r) := by
    intro y hy
    rw [mem_ball, Internal.spatialAffine_dist]
    have h := (lt_div_iff₀ hR).mp (mem_ball.mp hy)
    simpa only [mul_comm] using h
  let A : Space d →L[ℝ] Space d := R • (O : Space d →L[ℝ] Space d)
  have hF (y : Space d) : HasFDerivAt F A y :=
    (O.hasFDerivAt.const_smul R).const_add x₀
  have hFC : ContDiff ℝ 1 (F : Space d → Space d) := by
    change ContDiff ℝ 1 (fun y : Space d => x₀ + R • O y)
    fun_prop
  have hDeriv (y : Space d) (hy : y ∈ ball x (r / R)) :
      fderiv ℝ (ρ ∘ F) y = (fderiv ℝ ρ (F y)).comp A := by
    have hdiff : DifferentiableAt ℝ ρ (F y) :=
      ((hρC (F y) (hFit hy)).differentiableWithinAt (by decide)).differentiableAt
        (isOpen_ball.mem_nhds (hFit hy))
    exact (hdiff.hasFDerivAt.comp y (hF y)).fderiv
  refine ⟨r / R, div_pos hr hR, ρ ∘ F, hρC.comp hFC.contDiffOn hFit, hρ₀, ?_, ?_,
    fun y hy => hSide (F y) (hFit hy)⟩
  · rw [hDeriv x (mem_ball_self (div_pos hr hR))]
    intro hComp
    apply hρReg
    ext v
    have hv : A (R⁻¹ • O.symm v) = v := by
      simp [A, smul_smul, hR.ne']
    have hEval := DFunLike.congr_fun hComp (R⁻¹ • O.symm v)
    simpa only [ContinuousLinearMap.comp_apply, zero_apply, hv] using hEval
  let K := (C : ℝ) * R ^ α * ‖A‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K.toNNReal, ?_⟩
  intro y hy z hz
  have hOriginal := hC.dist_le (hFit hy) (hFit hz)
  rw [dist_eq_norm, Real.coe_toNNReal _ hα] at hOriginal
  rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK,
    ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm, hDeriv y hy, hDeriv z hz]
  have hSub : (fderiv ℝ ρ (F y)).comp A - (fderiv ℝ ρ (F z)).comp A =
      (fderiv ℝ ρ (F y) - fderiv ℝ ρ (F z)).comp A := by
    ext v
    simp
  rw [hSub]
  calc
    _ ≤ ‖fderiv ℝ ρ (F y) - fderiv ℝ ρ (F z)‖ * ‖A‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((C : ℝ) * dist (F y) (F z) ^ α) * ‖A‖ :=
      mul_le_mul_of_nonneg_right hOriginal (norm_nonneg _)
    _ = K * dist y z ^ α := by
      rw [Internal.spatialAffine_dist, Real.mul_rpow hR.le (dist_nonneg : 0 ≤ dist y z)]
      dsimp only [K]
      ring

end MathLeanDirichletHeatKernelBounds
