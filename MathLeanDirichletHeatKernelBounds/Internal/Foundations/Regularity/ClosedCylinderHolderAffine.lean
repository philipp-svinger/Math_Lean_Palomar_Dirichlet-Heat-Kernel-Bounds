/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderOscillationScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling

/-! Exact cylinder geometry and Hölder representative transport through affine coordinates. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A physical cylinder over the original domain pulls back to the same
relative cylinder over its affine preimage. -/
theorem spacetimeAffine_preimage_centeredCylinder_mul
    {d : ℕ} (s t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (Ω : Set (Space d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    spacetimeAffine t₀ x₀ R s hR O ⁻¹' centeredCylinder s Ω t₀ x₀ (R * ρ) =
      cylinder s (spatialAffine x₀ R hR O ⁻¹' Ω) ρ := by
  let A := timeAffine t₀ R s hR
  let X := spatialAffine x₀ R hR O
  have hBall : X ⁻¹' ball x₀ (R * ρ) = ball 0 ρ := by
    simpa only [X, spatialAffine_apply, map_zero, smul_zero, add_zero] using
      spatialAffine_preimage_ball x₀ R hR O (0 : Space d) ρ
  rw [← centeredCylinder_zero_eq]
  change (A ⁻¹' backwardInterval s t₀ (R * ρ)) ×ˢ (X ⁻¹' (Ω ∩ ball x₀ (R * ρ))) = _
  rw [timeAffine_preimage_backwardInterval_scaled s t₀ R ρ hR hρ, preimage_inter, hBall]
  rfl

/-- Push a normalized continuous representative and its full Hölder norm to
the closure of the physical cylinder. On a scale at most one the inverse
spatial Hölder scale also bounds the unchanged supremum component. -/
theorem closed_cylinder_holder_affine_pushforward
    {d : ℕ} {s β : ℝ} (hs : 0 < s) (hβ : 0 ≤ β)
    (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1)
    (O : Space d ≃ₗᵢ[ℝ] Space d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (u V : SpaceTime d → ℝ) (C : ℝ) :
    let P := spacetimeAffine t₀ x₀ R s hR O
    let A := centeredCylinder s Ω t₀ x₀ (R * ρ)
    let A₁ := cylinder s (spatialAffine x₀ R hR O ⁻¹' Ω) ρ
    let U (z : SpaceTime d) := u (P z)
    let v (z : SpaceTime d) := V (P.symm z)
    IsContinuousRepresentativeOn A₁ U V →
    ContinuousOn V (closure A₁) →
    parabolicHolderNorm s β (closure A₁) V ≤ ENNReal.ofReal C →
    IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
      parabolicHolderNorm s β (closure A) v ≤ ENNReal.ofReal (R ^ (-β) * C) := by
  intro P A A₁ U v hV hVClosed hVNorm
  have hA : P ⁻¹' A = A₁ :=
    spacetimeAffine_preimage_centeredCylinder_mul s t₀ x₀ hR O Ω hρ
  have hClose : P ⁻¹' closure A = closure A₁ := by rw [P.preimage_closure, hA]
  have hMap : MapsTo P.symm (closure A) (closure A₁) := by
    intro z hz
    rw [← hClose]
    simpa only [mem_preimage, P.apply_symm_apply] using hz
  have hCont : ContinuousOn v (closure A) :=
    hVClosed.comp P.symm.continuous.continuousOn hMap
  have hRep : u =ᵐ[volume.restrict A] v := by
    have hEq : U =ᵐ[volume.restrict (P ⁻¹' A)] V := by rw [hA]; exact hV.2
    have h := spacetimeAffine_ae_push t₀ x₀ R s hR O A hEq
    exact h.mono fun z hz => by
      change u (P (P.symm z)) = V (P.symm z) at hz
      simpa only [P.apply_symm_apply, v] using hz
  refine ⟨⟨hCont.mono subset_closure, hRep⟩, hCont, ?_⟩
  have hScale := parabolicHolderNorm_rescale β s hs (closure A) v t₀ x₀ R 1 hR one_pos O
  change parabolicHolderNorm s β (P ⁻¹' closure A) (fun z => (1 : ℝ)⁻¹ * v (P z)) = _ at hScale
  have hComp : (fun z => (1 : ℝ)⁻¹ * v (P z)) = V := by
    funext z
    simp only [inv_one, one_mul, v, P.symm_apply_apply]
  rw [hClose, hComp, inv_one, ENNReal.ofReal_one, one_mul, one_mul] at hScale
  let L := R ^ (-β)
  let k := ENNReal.ofReal (R ^ β)
  let l := ENNReal.ofReal L
  have hL : 0 ≤ L := Real.rpow_nonneg hR.le _
  have hk : k ≤ 1 := ENNReal.ofReal_le_one.mpr (Real.rpow_le_one hR.le hR₁ hβ)
  have hlk : l * k = 1 := by
    dsimp only [l, k, L]
    rw [← ENNReal.ofReal_mul hL, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero,
      ENNReal.ofReal_one]
  have hMul : k * parabolicHolderNorm s β (closure A) v ≤
      parabolicHolderNorm s β (closure A₁) V := by
    rw [parabolicHolderNorm_eq_sup_add_seminorm, mul_add, hScale]
    have hSup : k * parabolicSupNorm (closure A) v ≤ parabolicSupNorm (closure A) v := by
      simpa only [one_mul] using
        (mul_le_mul' hk le_rfl :
          k * parabolicSupNorm (closure A) v ≤ 1 * parabolicSupNorm (closure A) v)
    exact add_le_add hSup le_rfl
  calc
    _ = l * (k * parabolicHolderNorm s β (closure A) v) := by rw [← mul_assoc, hlk, one_mul]
    _ ≤ l * ENNReal.ofReal C := mul_le_mul' le_rfl (hMul.trans hVNorm)
    _ = _ := by rw [← ENNReal.ofReal_mul hL]

end MathLeanDirichletHeatKernelBounds.Internal

end
