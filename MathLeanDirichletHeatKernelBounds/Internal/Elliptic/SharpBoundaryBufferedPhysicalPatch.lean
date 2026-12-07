/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryGlobalKernel
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.C1AlphaAffinePullback
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! The global-kernel estimate on a strictly smaller physical cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A physical equation cylinder of radius at most one gives a sharp
representative on any strictly smaller concentric cylinder, with the
original source and whole-space height on the containing region. -/
theorem sharp_boundary_holder_on_buffered_physical_patch_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (x₀ : Space d)
    {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hR₁ : R ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ : ℝ) (J : Set ℝ) (V : Set (Space d)),
        backwardInterval s t₀ R ⊆ J → ball x₀ R ⊆ V →
      let A := centeredCylinder s Ω t₀ x₀ ρ
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (u f : SpaceTime d → ℝ),
        let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
        let F := mixedLpNorm q r J (Ω ∩ V) f
        let N := M.toReal + F.toReal
        IsWeakSolution s K J (Ω ∩ V) u f →
        u =ᵐ[volume.restrict (J ×ˢ (V \ Ω))] 0 →
        M < ∞ → F < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
          parabolicHolderNorm s s (closure A) v ≤ ENNReal.ofReal (C * N) ∧
          ∀ z ∈ closure A, z.2 ∈ frontier Ω → v z = 0 := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hR : 0 < R := hρ.trans hρR
  let η := ρ / R
  have hη : 0 < η := div_pos hρ hR
  have hη₁ : η < 1 := (div_lt_one hR).mpr hρR
  have hRadius : R * η = ρ := by dsimp only [η]; rw [mul_comm R, div_mul_cancel₀ _ hR.ne']
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let X := spatialAffine x₀ R hR O
  let Ω₁ := X ⁻¹' Ω
  have hΩ₁ : IsC1AlphaDomain α Ω₁ := hΩ.preimage_spatialAffine hα.le x₀ R hR O
  obtain ⟨C, hC, hSharp⟩ := sharp_boundary_holder_on_inner_patch_under_global_kernel_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hGap Ω₁ hΩ₁ hη hη₁
  refine ⟨R ^ (-s) * C, mul_pos (Real.rpow_pos_of_pos hR _) hC, ?_⟩
  intro t₀ J V hIJ hBV A K hK hKH u f M F N hu hZero hM hF
  let I := backwardInterval s t₀ R
  let J₁ := Ioo (-1 : ℝ) 0
  let P := spacetimeAffine t₀ x₀ R s hR O
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  let U (z : SpaceTime d) := u (P z)
  let G (z : SpaceTime d) := R ^ (2 * s) * f (P z)
  let M₁ := eLpNorm U ∞ (volume.restrict (J₁ ×ˢ univ))
  let F₁ := mixedLpNorm q r J₁ (Ω₁ ∩ ball 0 1) G
  let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
  obtain ⟨hWeak, hK₁, hKH₁, hZero₁, hM₁, hF₁⟩ := sharp_boundary_affine_data_on_region
    hd hs hσ (hlower.le.trans hupper) Ω hΩ.1 J V K hK t₀ x₀ R hR hR₁ O q r u f
    hIJ hBV hKH hu hZero hM
  have hF₁le : F₁ ≤ F := by
    change F₁ = ENNReal.ofReal (R ^ β) * mixedLpNorm q r I (Ω ∩ ball x₀ R) f at hF₁
    have hβ : 0 ≤ β := by dsimp only [β]; linarith only [hGap, hs]
    have hFactor : ENNReal.ofReal (R ^ β) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.rpow_le_one hR.le hR₁ hβ)
    rw [hF₁]
    refine (mul_le_mul' hFactor le_rfl).trans ?_
    rw [one_mul]
    exact Variational.Applications.frozen_mixed_source_norm_mono q r hIJ
      (inter_subset_inter_right _ hBV) hu.2.2.2.2.1
  obtain ⟨v, hv, hvC, hvN, hvTrace⟩ := hSharp K₁ hK₁ hKH₁ U G hWeak hZero₁
    (hM₁.trans_lt hM) (hF₁le.trans_lt hF)
  have hN : M₁.toReal + F₁.toReal ≤ N :=
    add_le_add (ENNReal.toReal_mono hM.ne hM₁) (ENNReal.toReal_mono hF.ne hF₁le)
  have hNorm : parabolicHolderNorm s s (closure (cylinder s Ω₁ η)) v ≤
      ENNReal.ofReal (C * N) :=
    hvN.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hN hC.le))
  obtain ⟨hRep, hCont, hNorm'⟩ := closed_cylinder_holder_affine_pushforward
    hs hs.le Ω t₀ x₀ hR hR₁ O hη.le u v (C * N) hv hvC hNorm
  refine ⟨fun z => v (P.symm z), ?_, ?_, ?_, ?_⟩
  · simpa only [A, P, hRadius] using hRep
  · simpa only [A, P, hRadius] using hCont
  · simpa only [A, P, hRadius, mul_assoc] using hNorm'
  · intro z hz hzFront
    have hPre : P ⁻¹' A = cylinder s Ω₁ η := by
      have h := spacetimeAffine_preimage_centeredCylinder_mul s t₀ x₀ hR O Ω hη.le
      simpa only [P, A, hRadius] using h
    have hClose : P ⁻¹' closure A = closure (cylinder s Ω₁ η) := by
      rw [P.preimage_closure, hPre]
    apply hvTrace (P.symm z)
    · rw [← hClose]
      simpa only [mem_preimage, P.apply_symm_apply] using hz
    · change (P.symm z).2 ∈ frontier (X ⁻¹' Ω)
      rw [← X.preimage_frontier]
      change X (P.symm z).2 ∈ frontier Ω
      have he : X (P.symm z).2 = z.2 := congrArg Prod.snd (P.apply_symm_apply z)
      rwa [he]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
