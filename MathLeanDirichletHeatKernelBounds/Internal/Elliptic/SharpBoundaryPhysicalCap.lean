/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryHolderOnFixedCap
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryAffineData
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.C1AlphaAffinePullback
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! The sharp closed boundary estimate in physical coordinates. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The supplied boundary chart gives a sharp representative on the original
physical cylinder. The actual source budget is the original mixed norm. -/
theorem sharp_boundary_holder_at_physical_cap_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (x₀ : Space d) (hx₀ : x₀ ∈ frontier Ω) (R : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (hIn : (spatialAffine x₀ R hR O ⁻¹' Ω) ∩ ball 0 1 ⊆ D)
    (hOut : D ⊆ (spatialAffine x₀ R hR O ⁻¹' Ω) ∩ ball 0 2)
    (hB : ball x₀ R ⊆ ball 0 1) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      ∀ (t₀ : ℝ), backwardInterval s t₀ R ⊆ J →
      let A := centeredCylinder s Ω t₀ x₀ (R * (1 / 16))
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
          parabolicHolderNorm s s (closure A) v ≤ ENNReal.ofReal (C * N) ∧
          ∀ z ∈ closure A, |v z| ≤ C * N * boundaryDistance Ω z.2 ^ s := by
  have hd : 0 < d := by exact_mod_cast
    (lt_trans (show 0 < 2 * s by positivity) hds)
  let X := spatialAffine x₀ R hR O
  let Ω₁ := X ⁻¹' Ω
  have hΩ₁ : IsC1AlphaDomain α Ω₁ := hΩ.preimage_spatialAffine hα.le x₀ R hR O
  have hFront : (0 : Space d) ∈ frontier Ω₁ := by
    change (0 : Space d) ∈ frontier (X ⁻¹' Ω)
    rw [← X.preimage_frontier]
    simpa only [mem_preimage, X, spatialAffine_apply, map_zero, smul_zero, add_zero] using hx₀
  obtain ⟨C, hC, hLocal⟩ := sharp_boundary_holder_on_closed_fixed_cap_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hGap Ω₁ D hΩ₁ hD hFront hIn hOut
  let L := R ^ (-s)
  have hL : 0 < L := Real.rpow_pos_of_pos hR _
  refine ⟨L * C, mul_pos hL hC, ?_⟩
  intro J t₀ hIJ A K hK hKH u f B M F N hu huZero hM hF
  let I := backwardInterval s t₀ R
  let P := spacetimeAffine t₀ x₀ R s hR O
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  let U (z : SpaceTime d) := u (P z)
  let G (z : SpaceTime d) := R ^ (2 * s) * f (P z)
  let A₁ := cylinder s Ω₁ (1 / 16)
  let M₁ := eLpNorm U ∞ (volume.restrict (J ×ˢ univ))
  let F₁ := mixedLpNorm q r J (Ω₁ ∩ ball 0 1) G
  let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
  obtain ⟨hWeak, hK₁, hKH₁, hZero₁, hM₁, hF₁⟩ := sharp_boundary_affine_data
    hd hs hσ (hlower.le.trans hupper) Ω hΩ.1 K hK t₀ x₀ R hR hR₁ O q r u f
    hIJ hB hKH hu huZero hM
  have hF₁le : F₁ ≤ F := by
    change F₁ = ENNReal.ofReal (R ^ β) * mixedLpNorm q r I (Ω ∩ ball x₀ R) f at hF₁
    have hβ : 0 ≤ β := by dsimp only [β]; linarith only [hGap, hs]
    have hFactor : ENNReal.ofReal (R ^ β) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.rpow_le_one hR.le hR₁ hβ)
    rw [hF₁]
    refine (mul_le_mul' hFactor le_rfl).trans ?_
    rw [one_mul]
    exact Variational.Applications.frozen_mixed_source_norm_mono q r hIJ
      (inter_subset_inter_right _ hB) hu.2.2.2.2.1
  obtain ⟨V, hV, hVClosed, hVNorm, hVGrowth⟩ := hLocal K₁ hK₁ hKH₁ U G hWeak hZero₁
    (hM₁.trans_lt hM) (hF₁le.trans_lt hF)
  let v (z : SpaceTime d) := V (P.symm z)
  have hA : P ⁻¹' A = A₁ :=
    spacetimeAffine_preimage_centeredCylinder_mul s t₀ x₀ hR O Ω (by norm_num)
  have hClose : P ⁻¹' closure A = closure A₁ := by rw [P.preimage_closure, hA]
  have hMap : MapsTo P.symm (closure A) (closure A₁) := by
    intro z hz
    rw [← hClose]
    simpa only [mem_preimage, P.apply_symm_apply] using hz
  have hN : M₁.toReal + F₁.toReal ≤ N :=
    add_le_add (ENNReal.toReal_mono hM.ne hM₁) (ENNReal.toReal_mono hF.ne hF₁le)
  have hNormV : parabolicHolderNorm s s (closure A₁) V ≤ ENNReal.ofReal (C * N) :=
    hVNorm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hN hC.le))
  obtain ⟨hRep, hCont, hNorm⟩ := closed_cylinder_holder_affine_pushforward
    hs hs.le Ω t₀ x₀ hR hR₁ O (ρ := 1 / 16) (by norm_num) u V (C * N)
    hV hVClosed hNormV
  refine ⟨v, hRep, hCont, ?_, ?_⟩
  · simpa only [L, mul_assoc] using hNorm
  · intro z hz
    have h := hVGrowth (P.symm z) (hMap hz)
    change |v z| ≤ C * (M₁.toReal + F₁.toReal) * boundaryDistance Ω₁ (P.symm z).2 ^ s at h
    have hx : X (P.symm z).2 = z.2 := congrArg Prod.snd (P.apply_symm_apply z)
    rw [show Ω₁ = spatialAffine x₀ R hR O ⁻¹' Ω from rfl, boundaryDistance_spatialAffine_preimage,
      show spatialAffine x₀ R hR O (P.symm z).2 = z.2 from hx,
      Real.mul_rpow (inv_nonneg.mpr hR.le) (boundaryDistance_nonneg Ω z.2),
      Real.inv_rpow hR.le, ← Real.rpow_neg hR.le] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hC.le)
      (mul_nonneg hL.le (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) s))).trans_eq ?_)
    change C * N * (L * boundaryDistance Ω z.2 ^ s) = _
    ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
