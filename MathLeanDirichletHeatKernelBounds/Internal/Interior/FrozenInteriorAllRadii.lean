/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalInteriorSourceHolder

/-! Interior Hölder regularity for the actual frozen kernel at any radius. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set Variational.Applications
open scoped ENNReal

/-- Parabolic dilation preserves simultaneous space and time shift invariance
of the actual frozen kernel. The freezing point and the dilation centre may differ. -/
theorem rescale_frozenKernel_shift_eq
    {d : ℕ} (K : Kernel d) (tF : ℝ) (xF : Space d)
    (s t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (t τ : ℝ) (x y h : Space d) :
    rescaleKernel (frozenKernel K tF xF) s t₀ x₀ R hR O (t + τ) (x + h) (y + h) =
      rescaleKernel (frozenKernel K tF xF) s t₀ x₀ R hR O t x y := by
  let X := spatialAffine x₀ R hR O
  let T := timeAffine t₀ R s hR
  have hX (z : Space d) : X (z + h) = X z + R • O h := by
    simp only [X, spatialAffine_apply, map_add, smul_add, add_assoc]
  change ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
      frozenKernel K tF xF (T (t + τ)) (X (x + h)) (X (y + h)) =
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * frozenKernel K tF xF (T t) (X x) (X y)
  rw [hX x, hX y]
  exact congrArg (fun k : ℝ≥0∞ => ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * k)
    ((frozenKernel_translation_invariant K tF xF (T (t + τ)) (R • O h) (X x) (X y)).trans
      (frozenKernel_time_independent K tF xF (T (t + τ)) (T t) (X x) (X y)))

/-- On any normalized window, in particular the unit cylinder, the dilated
frozen kernel satisfies the unit shift modulus with any nonnegative constant.
One may take the original upper ellipticity constant. -/
theorem isHolderKernelOn_rescale_frozenKernel
    {d : ℕ} {s σ upper : ℝ} (hupper : 0 ≤ upper)
    (K : Kernel d) (tF : ℝ) (xF : Space d)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (SpaceTime d)) :
    IsHolderKernelOn s σ upper A (rescaleKernel (frozenKernel K tF xF) s t₀ x₀ R hR O) := by
  intro t x y _ _ _ τ _ h _
  rw [rescale_frozenKernel_shift_eq K tF xF s t₀ x₀ R hR O t τ x y h, sub_self, abs_zero]
  exact div_nonneg
    (mul_nonneg hupper (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)))
    (Real.rpow_nonneg (norm_nonneg _) _)

/-- The actual frozen equation has a closed-half-cylinder Hölder representative
at every positive radius, including at the admissible forcing endpoint. -/
theorem publicWeak_frozenKernel_physical_interior_endpoint_holder_exists
    {d : ℕ} {s lower upper γ : ℝ} {q r : ℝ≥0∞}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hγF : γ ≤ 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (tF : ℝ) (xF : Space d) (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u f : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        IsWeakSolution s (frozenKernel K tF xF) (backwardInterval s t₀ R) (ball x₀ R) u f →
        mixedLpNorm q r (backwardInterval s t₀ R) (ball x₀ R) f < ∞ →
        (∀ᵐ t ∂volume.restrict (backwardInterval s t₀ R),
          tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn (centeredCylinder s univ t₀ x₀ (R / 2)) u v ∧
          ContinuousOn v (closure (centeredCylinder s univ t₀ x₀ (R / 2))) ∧
          parabolicHolderSeminorm s γ
            (closure (centeredCylinder s univ t₀ x₀ (R / 2))) v ≤
            ENNReal.ofReal (C * R ^ (-γ) *
              (R ^ (-(d : ℝ) / 2 - s) * (eLpNorm u 2 (volume.restrict
                  (backwardInterval s t₀ R ×ˢ ball x₀ R))).toReal + T +
                R ^ (2 * s - (2 * s * invExponent q + (d : ℝ) * invExponent r)) *
                  (mixedLpNorm q r (backwardInterval s t₀ R) (ball x₀ R) f).toReal)) := by
  obtain ⟨C, hC, hBound⟩ := interior_holder_with_rescaled_kernel_exists
    (σ := s) hs hs₁ hds hs (by linarith only [hs]) hlower hupper hγ hγmax hq hr hγF
  refine ⟨C, hC, ?_⟩
  intro K hK tF xF t₀ x₀ R hR
  exact hBound (frozenKernel K tF xF) (frozenKernel_isElliptic hK tF xF) t₀ x₀ R hR
    (isHolderKernelOn_rescale_frozenKernel (hlower.le.trans hupper) K tF xF t₀ x₀ R hR _ _)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
end
