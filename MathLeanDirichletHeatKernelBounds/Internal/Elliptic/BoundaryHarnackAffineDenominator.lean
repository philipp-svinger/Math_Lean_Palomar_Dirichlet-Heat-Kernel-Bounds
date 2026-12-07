/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainClosing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! Transport the actual denominator lower bound into the quotient chart. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The exact affine depth changes the quantitative lower coefficient by
`b^s`. The pulled-back a.e. comparison concerns the original field in the
chart, with the continuous representative used only in the physical bound. -/
theorem boundary_harnack_affine_denominator_lower
    {d : ℕ} {s b ρ C : ℝ} (hb : 0 < b) (hρ : 0 ≤ ρ)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (t₀ : ℝ) (x₀ : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (u U : SpaceTime d → ℝ) (V : Set (SpaceTime d)) (hU : IsContinuousRepresentativeOn V u U)
    (hFit : centeredCylinder s Ω t₀ x₀ (b * ρ) ⊆ V)
    (hLower : ∀ z ∈ centeredCylinder s Ω t₀ x₀ (b * ρ), C * boundaryDistance Ω z.2 ^ s ≤ U z) :
    let X := spatialAffine x₀ b hb O
    let P := spacetimeAffine t₀ x₀ b s hb O
    let Ω' := X ⁻¹' Ω
    ∀ᵐ z ∂volume.restrict (cylinder s Ω' ρ),
      (C * b ^ s) * boundaryDistance Ω' z.2 ^ s ≤ u (P z) := by
  intro X P Ω'
  let Q := centeredCylinder s Ω t₀ x₀ (b * ρ)
  let Q' := cylinder s Ω' ρ
  have hPre : P ⁻¹' Q = Q' :=
    spacetimeAffine_preimage_centeredCylinder_mul s t₀ x₀ hb O Ω hρ
  have hPull := spacetimeAffine_ae_pull t₀ x₀ b s hb O Q
    (ae_restrict_of_ae_restrict_of_subset hFit hU.2)
  change (fun w => u (P w)) =ᵐ[volume.restrict (P ⁻¹' Q)] fun w => U (P w) at hPull
  rw [hPre] at hPull
  have hQopen : IsOpen Q' := isOpen_Ioo.prod ((hΩ.preimage X.continuous).inter isOpen_ball)
  filter_upwards [hPull, ae_restrict_mem hQopen.measurableSet] with z hz hZ
  have hIn : P z ∈ Q := by
    change z ∈ P ⁻¹' Q
    rwa [hPre]
  have hDepth : boundaryDistance Ω (P z).2 = b * boundaryDistance Ω' z.2 := by
    have hImage : X '' Ω' = Ω := Set.image_preimage_eq Ω X.surjective
    have h := boundaryDistance_spatialAffine_image x₀ b hb O Ω' z.2
    rwa [hImage] at h
  have hBound := hLower (P z) hIn
  rw [hDepth, Real.mul_rpow hb.le (boundaryDistance_nonneg Ω' z.2), ← mul_assoc] at hBound
  exact hBound.trans_eq hz.symm

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
