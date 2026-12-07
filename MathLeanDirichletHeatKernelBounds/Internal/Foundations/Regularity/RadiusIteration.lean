/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExcessIteration

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.ExcessIteration

open MathLeanDirichletHeatKernelBounds.Internal

/-- Select one radius before the forcing and excess, and use its fixed perturbation
at every iteration step. No monotonicity of the excess is assumed. -/
theorem fixed_radius_excess (A α β θ σ : ℝ)
    (hA : 0 < A) (hβ : 0 < β) (hα : β < α) (hθ : 1 < θ)
    (hσ : 0 < σ) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧
      ∀ (B : ℝ) (Φ : ℝ → ℝ), 0 ≤ B →
        (∀ R, 0 < R → 0 ≤ Φ R) →
        (∀ R, 0 < R → R ≤ R₀ → ∀ m : ℕ,
          Φ ((θ⁻¹) ^ m * R) ≤
            A * ((θ⁻¹) ^ ((m : ℝ) * α) + R₀ ^ σ) * Φ R + B * R ^ β) →
        ∀ R, 0 < R → R ≤ R₀ → ∀ m : ℕ,
          Φ ((θ⁻¹) ^ m * R) ≤
            C * (Φ R / R ^ β + B) * ((θ⁻¹) ^ m * R) ^ β := by
  obtain ⟨η₀, C, hη₀, hC, hiter⟩ :=
    geometricScaleIteration A α β θ hA hβ hα hθ
  let R₀ : ℝ := min 1 (η₀ ^ (1 / σ))
  have hR₀ : 0 < R₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos hη₀ _)
  have hsmall : R₀ ^ σ ≤ η₀ := by
    have hle : R₀ ≤ η₀ ^ (1 / σ) := min_le_right _ _
    have hp := Real.rpow_le_rpow hR₀.le hle hσ.le
    have heq : (η₀ ^ (1 / σ)) ^ σ = η₀ := by
      rw [← Real.rpow_mul hη₀.le]
      have hσne : σ ≠ 0 := ne_of_gt hσ
      simp [hσne]
    simpa only [heq] using hp
  refine ⟨R₀, C, hR₀, hC, ?_⟩
  intro B Φ hB hΦ hrec R hR hRR₀ m
  exact hiter B R₀ Φ (R₀ ^ σ) hB hR₀
    (Real.rpow_nonneg hR₀.le _) hsmall hΦ hrec R hR hRR₀ m

end MathLeanDirichletHeatKernelBounds.Internal.ExcessIteration
