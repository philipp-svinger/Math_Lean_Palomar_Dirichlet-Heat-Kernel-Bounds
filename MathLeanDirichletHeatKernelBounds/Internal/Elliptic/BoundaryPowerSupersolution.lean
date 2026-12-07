/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryPowerOperator
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryDistanceSecondDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Small powers of the regularized distance are strict pointwise supersolutions. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

/-- On a bounded open domain with a scale-uniform exterior density, a
small power of the actual smooth regularized distance is a strict
supersolution for the positive symmetric operator. The threshold and
the lower-bound coefficient precede the domain, kernel and exponent. -/
theorem exists_small_regularized_boundaryDistance_power_supersolution
    {d : ℕ} (hd : 0 < d) {s lower upper c : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) (hc : 0 < c) :
    ∃ κ₀ γ : ℝ, 0 < κ₀ ∧ κ₀ ≤ s ∧ 0 < γ ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω → Ωᶜ.Nonempty →
      ExteriorMeasureDensityAllScales Ω c →
      ∃ δ : Space d → ℝ, LipschitzWith 2 δ ∧ ContDiffOn ℝ ∞ δ Ω ∧
        (∀ y, (2 / 3) * boundaryDistance Ω y ≤ δ y ∧ δ y ≤ 2 * boundaryDistance Ω y) ∧
        ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        ∀ (t κ : ℝ), 0 < κ → κ ≤ κ₀ → ∀ x ∈ Ω,
          let W (y : Space d) := δ y ^ κ
          let G (y : Space d) := symmetricKernelIncrement W x y * (K t x y).toReal
          Integrable G ∧ γ * boundaryDistance Ω x ^ (κ - 2 * s) ≤ ∫ y, G y := by
  obtain ⟨C₀, hC₀, hRegularized⟩ :=
    exists_smooth_regularized_boundaryDistance_with_secondDifference d
  obtain ⟨C, hC, hOperator⟩ :=
    boundaryPower_operator_lower_of_secondDifference_exists (d := d) hd hs hs₁ hlower hupper hC₀
  obtain ⟨A, hA, hExteriorKernel⟩ :=
    real_kernel_integral_exterior_lower_exists (d := d) hd hs hlower hupper hc
  let κ₀ := min (s / 2) (A / (2 * C))
  let γ := (A / 2) * (2 / 3 : ℝ) ^ s
  have hκ₀ : 0 < κ₀ := lt_min (half_pos hs) (div_pos hA (by positivity))
  have hκs : κ₀ ≤ s := (min_le_left _ _).trans (by linarith only [hs])
  have hγ : 0 < γ := mul_pos (half_pos hA) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨κ₀, γ, hκ₀, hκs, hγ, ?_⟩
  intro Ω hΩ hbΩ hExterior hDensity
  obtain ⟨δ, hLip, hSmooth, hCompare, hQuad⟩ := hRegularized Ω hΩ hExterior
  refine ⟨δ, hLip, hSmooth, hCompare, ?_⟩
  intro K hK t κ hκ hSmall x hx W G
  have hκs' := hSmall.trans hκs
  have hδ (y : Space d) : 0 ≤ δ y :=
    (mul_nonneg (by norm_num) (boundaryDistance_nonneg Ω y)).trans (hCompare y).1
  have hPositive (y : Space d) (hy : y ∈ Ω) : 0 < δ y :=
    (mul_pos (by norm_num) (boundaryDistance_pos hΩ hExterior hy)).trans_le (hCompare y).1
  have hWcont : Continuous W := (Real.continuous_rpow_const hκ.le).comp hLip.continuous
  have hW₂ : ContDiffOn ℝ 2 W Ω :=
    (hSmooth.rpow_const_of_ne (fun y hy => (hPositive y hy).ne')).of_le
      (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  obtain ⟨z, hz⟩ := hExterior
  obtain ⟨R, hR, hBall⟩ := hbΩ.subset_ball_lt 0 z
  have hBound (y : Space d) : |W y| ≤ (2 * R) ^ κ := by
    by_cases hy : y ∈ Ω
    · have hDy := boundaryDistance_le_add_dist Ω y z
      rw [boundaryDistance_zero_of_compl hz, zero_add] at hDy
      have hD : δ y ≤ 2 * R := (hCompare y).2.trans
        (mul_le_mul_of_nonneg_left (hDy.trans (mem_ball.mp (hBall hy)).le) (by norm_num))
      change |δ y ^ κ| ≤ _
      rw [abs_of_nonneg (Real.rpow_nonneg (hδ y) _)]
      exact Real.rpow_le_rpow (hδ y) hD hκ.le
    · have hZero : δ y = 0 :=
        le_antisymm (by simpa only [boundaryDistance_zero_of_compl hy, mul_zero] using (hCompare
          y).2)
          (hδ y)
      change |δ y ^ κ| ≤ _
      rw [hZero, Real.zero_rpow hκ.ne', abs_zero]
      positivity
  have hG : Integrable G := integrable_symmetricKernelIncrement_of_locally_contDiff
    hd hs hs₁ hlower hupper K hK t Ω hΩ W hWcont hW₂ _ hBound x hx
  refine ⟨hG, ?_⟩
  let D := boundaryDistance Ω x
  have hD : 0 < D := boundaryDistance_pos hΩ ⟨z, hz⟩ hx
  have hWnonneg : 0 ≤ W x := Real.rpow_nonneg (hδ x) _
  have hKernel := (hExteriorKernel Ω hΩ ⟨z, hz⟩ hDensity K hK t x hx).2
  have hLower := hOperator Ω hΩ ⟨z, hz⟩ δ hLip hCompare hQuad K hK t κ hκ hκs' x hx hG
  have hCost : C * κ ≤ A / 2 := by
    have hfit : κ ≤ A / (2 * C) := hSmall.trans (min_le_right _ _)
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp hfit
    nlinarith only [h]
  have hWlower : (2 / 3 : ℝ) ^ s * D ^ κ ≤ W x := by
    change (2 / 3 : ℝ) ^ s * D ^ κ ≤ δ x ^ κ
    calc
      _ ≤ (2 / 3 : ℝ) ^ κ * D ^ κ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hκs')
        (Real.rpow_nonneg hD.le _)
      _ = ((2 / 3 : ℝ) * D) ^ κ := (Real.mul_rpow (by norm_num) hD.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (hCompare x).1 hκ.le
  calc
    γ * D ^ (κ - 2 * s) = (A / 2) * ((2 / 3 : ℝ) ^ s * D ^ κ) * D ^ (-2 * s) := by
      dsimp only [γ]
      rw [show κ - 2 * s = κ + (-2 * s) by ring, Real.rpow_add hD]
      ring
    _ ≤ (A / 2) * W x * D ^ (-2 * s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWlower (half_pos hA).le)
        (Real.rpow_nonneg hD.le _)
    _ ≤ (A - C * κ) * W x * D ^ (-2 * s) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hCost]) hWnonneg) (Real.rpow_nonneg hD.le _)
    _ = W x * (A * D ^ (-2 * s)) - C * κ * W x * D ^ (-2 * s) := by ring
    _ ≤ W x * (∫ y in Ωᶜ, (K t x y).toReal) - C * κ * W x * D ^ (-2 * s) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hKernel hWnonneg) _
    _ ≤ _ := hLower

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
