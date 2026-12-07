/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpInteriorClosedCap
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! The original mixed-source solution on the closure of an interior physical cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A physical interior ball gives a sharp Hölder representative on its
closed half cylinder, with the original mixed forcing and whole-space height. -/
theorem sharp_interior_holder_at_physical_cap_exists
    {d : ℕ} {s σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R → R ≤ 1 →
        backwardInterval s t₀ R ⊆ J → ball x₀ R ⊆ Ω ∩ ball 0 1 →
      let A := centeredCylinder s (univ : Set (Space d)) t₀ x₀ (R * (1 / 2))
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (u f : SpaceTime d → ℝ),
        let B := Ω ∩ ball (0 : Space d) 1
        let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
        let F := mixedLpNorm q r J B f
        let N := M.toReal + F.toReal
        IsWeakSolution s K J B u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
        M < ∞ → F < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
          parabolicHolderNorm s s (closure A) v ≤ ENNReal.ofReal (C * R ^ (-s) * N) := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  obtain ⟨C, hC, hInterior⟩ := sharp_interior_holder_on_closed_unit_half_exists
    hs hs₁ hds hσ hσs hlower hupper hq hr hGap
  refine ⟨C, hC, ?_⟩
  intro J Ω hΩ t₀ x₀ R hR hR₁ hIJ hBall A K hK hKH u f B M F N hu huZero hM hF
  let I := backwardInterval s t₀ R
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let X := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let Ω₁ := X ⁻¹' Ω
  let B₁ := ball (0 : Space d) 1
  let U (z : SpaceTime d) := u (P z)
  let G (z : SpaceTime d) := R ^ (2 * s) * f (P z)
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  let M₁ := eLpNorm U ∞ (volume.restrict (J ×ˢ univ))
  let F₁ := mixedLpNorm q r J B₁ G
  let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
  obtain ⟨hWeak, hK₁, hKH₁, _, hM₁, hF₁⟩ := sharp_boundary_affine_data
    hd hs hσ (hlower.le.trans hupper) Ω hΩ K hK t₀ x₀ R hR hR₁ O q r u f
    hIJ (hBall.trans inter_subset_right) hKH hu huZero hM
  have hBall₁ : X ⁻¹' ball x₀ R = B₁ := by
    simpa only [X, B₁, spatialAffine_apply, map_zero, smul_zero, add_zero, mul_one] using
      spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1
  have hE : Ω₁ ∩ B₁ = B₁ := by
    refine inter_eq_right.mpr ?_
    rw [← hBall₁]
    exact preimage_mono (hBall.trans inter_subset_left)
  change IsWeakSolution s K₁ J (Ω₁ ∩ B₁) U G at hWeak
  change mixedLpNorm q r J (Ω₁ ∩ B₁) G =
    ENNReal.ofReal (R ^ β) * mixedLpNorm q r I (Ω ∩ ball x₀ R) f at hF₁
  rw [hE] at hWeak hF₁
  have hF₁le : F₁ ≤ F := by
    change mixedLpNorm q r J B₁ G ≤ _
    rw [hF₁]
    have hβ : 0 ≤ β := by dsimp only [β]; linarith only [hGap, hs]
    have hFactor : ENNReal.ofReal (R ^ β) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.rpow_le_one hR.le hR₁ hβ)
    refine (mul_le_mul' hFactor le_rfl).trans ?_
    rw [one_mul]
    exact Variational.Applications.frozen_mixed_source_norm_mono q r hIJ
      (inter_subset_inter_right _ (hBall.trans inter_subset_right)) hu.2.2.2.2.1
  have hM₁fin : M₁ < ∞ := hM₁.trans_lt hM
  have hHeight := Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict (J ×ˢ univ)) U hM₁fin
  obtain ⟨V, hV, hVCont, hVNorm⟩ := hInterior K₁ hK₁ hKH₁ U G M₁.toReal
    ENNReal.toReal_nonneg hWeak hHeight (hF₁le.trans_lt hF)
  have hN : M₁.toReal + F₁.toReal ≤ N :=
    add_le_add (ENNReal.toReal_mono hM.ne hM₁) (ENNReal.toReal_mono hF.ne hF₁le)
  have hVNorm' : parabolicHolderNorm s s (closure (cylinder s univ (1 / 2))) V ≤
      ENNReal.ofReal (C * N) := hVNorm.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hN hC.le))
  have hV' : IsContinuousRepresentativeOn
      (cylinder s (X ⁻¹' (univ : Set (Space d))) (1 / 2)) U V := by
    simpa only [preimage_univ] using hV
  obtain ⟨hRep, hCont, hNorm⟩ := closed_cylinder_holder_affine_pushforward
    hs hs.le (univ : Set (Space d)) t₀ x₀ hR hR₁ O (ρ := 1 / 2) (by norm_num) u V (C * N)
    hV' (by simpa only [preimage_univ] using hVCont) (by simpa only [preimage_univ] using hVNorm')
  refine ⟨fun z => V (P.symm z), hRep, hCont, ?_⟩
  simpa only [mul_left_comm (R ^ (-s)) C N, mul_assoc] using hNorm

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
