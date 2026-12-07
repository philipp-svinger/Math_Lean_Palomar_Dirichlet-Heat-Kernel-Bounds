/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorEndpointDilation
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitInteriorSourceHolder

/-! Physical interior Hölder estimates up to the forcing endpoint. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The normalized kernel modulus alone determines the coefficient input
after dilation. This also applies at arbitrary radii to a frozen kernel. -/
theorem interior_holder_with_rescaled_kernel_exists
    {d : ℕ} {s σ lower upper γ : ℝ} {q r : ℝ≥0∞}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hγF : γ ≤ 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R),
        IsHolderKernelOn s σ upper (centeredCylinder s univ 0 0 1)
          (rescaleKernel K s t₀ x₀ R hR (LinearIsometryEquiv.refl ℝ _)) →
      ∀ (u f : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        IsWeakSolution s K (backwardInterval s t₀ R) (ball x₀ R) u f →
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
  have hd : 0 < d := by
    have hTwoS : 0 < 2 * s := by positivity
    exact_mod_cast hTwoS.trans hds
  obtain ⟨C, hC, hUnit⟩ := publicWeak_unit_interior_source_holder_exists
    hs hs₁ hds hσ hσs hlower hupper hγ hγmax hq hr hγF
  refine ⟨C, hC, ?_⟩
  intro K hK t₀ x₀ R hR hKH₁ u f T hT hWeak hF hTail
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine t₀ x₀ R s hR O
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  let U (z : SpaceTime d) := u (P z)
  let F (z : SpaceTime d) := R ^ (2 * s) * f (P z)
  obtain ⟨hWeak₁, hK₁, _, hL2₁, hF₁, hFReal, hTail₁⟩ :=
    interior_endpoint_unit_data_affine hd hs t₀ x₀ R hR O K
      hK u f hWeak T hF hTail
  obtain ⟨V, hVRep, hVCont, hVNorm⟩ := hUnit K₁ hK₁ hKH₁ U F hWeak₁ T hT hF₁ hTail₁
  rw [parabolicHolderNorm_eq_sup_add_seminorm] at hVNorm
  have hVHolder := (le_add_of_nonneg_left (bot_le :
    0 ≤ parabolicSupNorm (closure (centeredCylinder s univ 0 0 (1 / 2))) V)).trans hVNorm
  let A₁ := (eLpNorm U 2 (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1))).toReal +
    T + (mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) F).toReal
  obtain ⟨hRep, hCont, hHolder⟩ :=
    closed_half_cylinder_holder_seminorm_affine_pushforward hs t₀ x₀ hR O u V (C * A₁)
      hVRep hVCont hVHolder
  refine ⟨fun z => V (P.symm z), hRep, hCont, ?_⟩
  dsimp only [A₁] at hHolder
  rw [hL2₁, hFReal, ← mul_assoc, mul_comm (R ^ (-γ)) C] at hHolder
  exact hHolder

/-- Local Hölder regularity on a physical half-cylinder of radius at most one, including equality
in the mixed-forcing constraint. -/
theorem publicWeak_physical_interior_endpoint_holder_exists
    {d : ℕ} {s σ lower upper γ : ℝ} {q r : ℝ≥0∞}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hγF : γ ≤ 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R → R ≤ 1 →
        IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ x₀ R) K →
      ∀ (u f : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        IsWeakSolution s K (backwardInterval s t₀ R) (ball x₀ R) u f →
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
    hs hs₁ hds hσ hσs hlower hupper hγ hγmax hq hr hγF
  refine ⟨C, hC, ?_⟩
  intro K hK t₀ x₀ R hR hR₁ hKH
  exact hBound K hK t₀ x₀ R hR (isHolderKernelOn_rescale_centered_unit
    hs hσ (hlower.le.trans hupper) t₀ x₀ R hR hR₁ _ K hKH)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
end
