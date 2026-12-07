/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBarrierDepthHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergyDensity

/-! Pointwise energy density of a stationary harmonic `C^s` profile. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- A bounded globally `C^s` profile, harmonic in the domain and zero on its
frontier, has pointwise fractional energy density at most a structural
multiple of `1 + boundaryDistance⁻ᵋ`. -/
theorem stationary_harmonic_barrier_energy_density_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hε : 0 < ε) (hεs : ε < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (D : Set (Space d)), IsOpen D → Dᶜ.Nonempty →
      ∀ (u : Space d → ℝ), MemHs s u → Continuous u →
        (∀ z ∈ frontier D, u z = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ H M : ℝ, 0 ≤ H → 0 ≤ M →
        (∀ x, |u x| ≤ M) → (∀ x y, |u x - u y| ≤ H * ‖x - y‖ ^ s) →
      ∀ x ∈ D,
        let F : Space d → ℝ := fun y => (u x - u y) ^ 2 / ‖y - x‖ ^ ((d : ℝ) + 2 * s)
        Integrable F volume ∧ (∫ y, F y) ≤ C * (H + M) ^ 2 * (1 + boundaryDistance D x ^ (-ε)) := by
  let α := (s + min (2 * s) 1) / 2
  have hmin : s < min (2 * s) 1 := lt_min (by linarith) hs₁
  have hα : s < α := by dsimp [α]; linarith
  have hαmax : α < min (2 * s) 1 := by dsimp [α]; linarith
  obtain ⟨θ, P, hθ, _, hP, hNear⟩ := stationary_harmonic_boundary_depth_holder_exists
    hd hs hs₁ hlower hupper hα hαmax
  obtain ⟨A, B, hA, hB, hIntegrate⟩ := fractionalEnergyDensity_integrable_bound_exists hd hα hε
  let C₁ := A * P ^ 2
  let C₂ := 4 * B * θ ^ (-ε)
  have hC₁ : 0 < C₁ := mul_pos hA (sq_pos_of_pos hP)
  have hC₂ : 0 < C₂ := mul_pos (mul_pos (by norm_num) hB) (Real.rpow_pos_of_pos hθ _)
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro K₀ hK htrans D hD hne u hu huCont hZero hForm H M hH hM hBound hGlobal x hx F
  let δ := boundaryDistance D x
  let r := θ * δ
  let Q := H + M
  have hδ : 0 < δ := boundaryDistance_pos hD hne hx
  have hr : 0 < r := mul_pos hθ hδ
  have hQ : 0 ≤ Q := add_nonneg hH hM
  have hNear' (y : Space d) (hy : y ∈ ball x r) :
      |u x - u y| ≤ (P * Q) * r ^ (s - α) * ‖y - x‖ ^ α := by
    have h := hNear K₀ hK htrans D hD hne u hu huCont hZero hForm H hH hGlobal x hx y hy
    apply h.trans
    change P * H * r ^ (s - α) * ‖y - x‖ ^ α ≤ _
    gcongr
    exact le_add_of_nonneg_right hM
  have hFar (y : Space d) (hy : y ∉ ball x r) :
      |u x - u y| ≤ (2 * Q) * ‖y - x‖ ^ (s - ε / 2) := by
    have hyx : y ≠ x := fun h => hy (h ▸ mem_ball_self hr)
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    by_cases hle : ‖y - x‖ ≤ 1
    · have h := hGlobal x y
      rw [norm_sub_rev x y] at h
      calc
        _ ≤ H * ‖y - x‖ ^ s := h
        _ ≤ H * ‖y - x‖ ^ (s - ε / 2) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hpos hle (by linarith)) hH
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [Q]; linarith)
          (Real.rpow_nonneg hpos.le _)
    · calc
        _ ≤ |u x| + |u y| := abs_sub _ _
        _ ≤ M + M := add_le_add (hBound x) (hBound y)
        _ ≤ (2 * Q) * 1 := by dsimp only [Q]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (le_of_not_ge hle) (by linarith)) (by positivity)
  obtain ⟨hInt, hI⟩ := hIntegrate u huCont.measurable.aemeasurable x r
    (P * Q) (2 * Q) hr hNear' hFar
  refine ⟨hInt, hI.trans ?_⟩
  have hδPow : 0 ≤ δ ^ (-ε) := Real.rpow_nonneg hδ.le _
  change A * (P * Q) ^ 2 + B * (2 * Q) ^ 2 * r ^ (-ε) ≤ (C₁ + C₂) * Q ^ 2 * (1 + δ ^ (-ε))
  calc
    _ = (C₁ + C₂ * δ ^ (-ε)) * Q ^ 2 := by
      dsimp only [r, C₁, C₂]
      rw [Real.mul_rpow hθ.le hδ.le]
      ring
    _ ≤ (C₁ + C₂) * (1 + δ ^ (-ε)) * Q ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [hC₂, mul_nonneg hC₁.le hδPow]
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
