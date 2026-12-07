/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SubcriticalBoundaryDistanceGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ParabolicPatchFit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundedPatchCylinderDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyCompactPatchHolder
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyExcessAllRadii
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! The true solution has subcritical distance growth before the moving quotient is formed. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

-- The proof specializes the Morrey mass and Hölder estimates to the same physical patch.
/-- A representative of the original globally bounded solution has growth
`d_Ω^(s-η)` on the quarter patch. The original mixed source norm enters
with the same constant as the global height. -/
theorem subcritical_boundary_growth_on_compact_patch_exists
    {d : ℕ} {s α σ η lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) (hσs : σ < s) (hη : 0 < η) (hηs : η < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let P := cylinder s Ω (1 / 2)
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (u f : SpaceTime d → ℝ),
        let D := Ω ∩ ball (0 : Space d) 1
        let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
        let F := mixedLpNorm q r J D f
        IsWeakSolution s K J D u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball 0 1 \ Ω))] 0 →
        M < ∞ → F < ∞ →
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn P u v ∧
          ContinuousOn v (closure P) ∧
          ∀ z ∈ cylinder s Ω (1 / 4),
            |v z| ≤ C * (M.toReal + F.toReal) * boundaryDistance Ω z.2 ^ (s - η) := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hgap₂ : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s :=
    by linarith only [hgap, hs]
  let p := (d : ℝ) + 2 * s
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let γ := s - η
  have hγ : 0 < γ := sub_pos.mpr hηs
  have hk : k < s := hgap
  obtain ⟨Ch, hCh, hHolder⟩ := morrey_holder_on_compact_patch_exists
    hd hs hs₁ hds hα hσ hσs hη hηs hlower hupper hq hr hgap₂ hΩ hΩc
  obtain ⟨Rfit, hRfit, hFit⟩ := centered_cylinders_fit_inside_origin_patch_exists
    (d := d) (a := 1 / 4) (b := 1 / 2) hs (by norm_num) (by norm_num)
  obtain ⟨Cm, R, hCm, hR, hR16, hRRfit, hMorrey⟩ :=
    morrey_excess_all_radii_on_compact_patch_with_cap_exists
      hd hs hs₁ hds hα hσ hσs hη hηs hlower hupper hq hr hgap₂ hΩ hΩc Rfit hRfit
  obtain ⟨b₀, hb₀, hDensity⟩ := bounded_patch_cylinder_real_volume_lower_exists
    hd hΩ hα.1 hΩc hs 0 (1 / 4) (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Cb, hCb, hRaw⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  let H := Ch * (1 + Cb)
  let A := Cm * (1 + Cb)
  have hH : 0 < H := by dsimp only [H]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  obtain ⟨C, hC, hGrowth⟩ := subcritical_boundary_distance_growth_exists hd hs hηs hR hb₀ hA hH
  refine ⟨C, hC, ?_⟩
  intro J P K hK hKH u f D M F hu huZero hM hF
  let N := M.toReal + F.toReal
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hM₀ : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hMglobal := Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict (J ×ˢ univ)) u hM
  have hMlocal : ∀ᵐ z ∂volume.restrict (J ×ˢ ball (0 : Space d) 1), |u z| ≤ M.toReal :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono le_rfl (subset_univ _)) hMglobal
  let S := tailTimeNorm ∞ J s 1 (0 : Space d) u
  let L := Cb * M.toReal
  have hL : 0 ≤ L := mul_nonneg hCb.le hM₀
  have hTail := (hRaw (-1) 0 (by norm_num) 0 1 M.toReal one_pos hM₀ ∞ u
    hu.2.2.2.1 hMglobal).1
  have hS : S ≤ ENNReal.ofReal L :=
    ordinaryTailTimeNorm_top_le_of_ae s 1 J 0 u hu.2.2.2.1 _ hTail
  have hSFin := hS.trans_lt ENNReal.ofReal_lt_top
  have hSReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS).trans_eq (ENNReal.toReal_ofReal hL)
  have hKH' : IsHolderKernelOn s σ upper (cylinder s univ 1) K := by
    intro t x y hx hy
    exact hKH t x y ⟨by simpa only [cylinder, Real.one_rpow] using hx.1, mem_univ _⟩
      ⟨by simpa only [cylinder, Real.one_rpow] using hy.1, mem_univ _⟩
  obtain ⟨v, hv, hvCont, hNorm⟩ :=
    hHolder K hK hKH' u f M.toReal hM₀ hu huZero hF hMlocal hSFin
  have hΓ : min (s - η) (2 * s - k) = γ := min_eq_left (by linarith only [hk, hη])
  have hNorm' : parabolicHolderNorm s γ (closure P) v ≤ ENNReal.ofReal (H * N) := by
    rw [hΓ] at hNorm
    refine hNorm.trans (ENNReal.ofReal_le_ofReal ?_)
    have hData : M.toReal + S.toReal + F.toReal ≤ (1 + Cb) * N := by
      have h := add_le_add (add_le_add (le_refl M.toReal) hSReal) (le_refl F.toReal)
      refine h.trans ?_
      dsimp only [L, N]
      nlinarith only [mul_nonneg hCb.le (ENNReal.toReal_nonneg (a := F))]
    exact (mul_le_mul_of_nonneg_left hData hCh.le).trans_eq (by dsimp only [H]; ring)
  have hNormFin := (hNorm'.trans_lt ENNReal.ofReal_lt_top).ne
  have hRealNorm := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm').trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hH.le hN))
  refine ⟨v, hv, hvCont, ?_⟩
  rintro ⟨t₀, x₀⟩ hz
  have hx : x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 4) := hz.2
  have hSmall : cylinder s Ω (1 / 4) ⊆ P := by
    change cylinder s Ω (1 / 4) ⊆ cylinder s Ω (1 / 2)
    rw [← centeredCylinder_zero_eq s Ω (1 / 4), ← centeredCylinder_zero_eq s Ω (1 / 2)]
    exact centeredCylinder_mono hs (by norm_num) (by norm_num)
  have hzP := hSmall hz
  have hzTop : (t₀, x₀) ∈ cylinder s univ (1 / 4) := ⟨hz.1, mem_univ _, hx.2⟩
  obtain ⟨hTime, hBall⟩ := hFit t₀ x₀ hzTop R hR hRRfit
  have hHalfJ : backwardInterval s 0 (1 / 2) ⊆ J := by
    have hp : (1 / 2 : ℝ) ^ (2 * s) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    exact Ioo_subset_Ioo (by linarith only [hp]) le_rfl
  let I := backwardInterval s t₀ R
  let E := Ω ∩ ball x₀ R
  have hIJ : I ⊆ J := hTime.trans hHalfJ
  have htJ : t₀ ∈ J := hHalfJ (by simpa only [backwardInterval, zero_sub] using hzP.1)
  have hBall₁ := hBall.trans (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hDE : E ⊆ D := inter_subset_inter_right Ω hBall₁
  have hWE := IsWeakSolution.restrict s K J I D E u f hu
    isOpen_Ioo hIJ (hΩ.1.inter isOpen_ball) hDE
  have hZeroE : u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ (Set.sdiff_subset_sdiff_left hBall₁)) huZero
  have hFE := frozen_mixed_source_norm_mono q r hIJ hDE hu.2.2.2.2.1
  have hM_E : ∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M.toReal :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ le_rfl) hMlocal
  have hST : tailTimeNorm ∞ I s 1 (0 : Space d) u ≤ ENNReal.ofReal L :=
    ordinaryTailTimeNorm_top_le_of_ae s 1 I 0 u hWE.2.2.2.1 _
      (ae_mono (Measure.restrict_mono hIJ le_rfl) hTail)
  have hSTFin := hST.trans_lt ENNReal.ofReal_lt_top
  have hSTReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hST).trans_eq
    (ENNReal.toReal_ofReal hL)
  have hMass := hMorrey K hK hKH' t₀ x₀ htJ (ball_subset_ball (by norm_num) hx.2)
    u f M.toReal hM₀ hWE hZeroE (hFE.trans_lt hF) hM_E hSTFin
  have hSup := (parabolicHolder_pointwise_of_finite s γ (closure P) v hNormFin).1
    (t₀, x₀) (subset_closure hzP)
  refine hGrowth Ω hΩ.1 hΩc t₀ x₀ hx.1 P hzP u v N hN hv.2 (hSup.trans hRealNorm) ?_ ?_
  · intro z hz'
    have h := parabolicHolder_difference_of_finite s γ hs hγ (closure P) v hNormFin
      (subset_closure hzP) (subset_closure hz')
    exact h.trans (mul_le_mul_of_nonneg_right hRealNorm (by positivity))
  · intro ρ hρ hρR
    let Q := centeredCylinder s Ω t₀ x₀ ρ
    obtain ⟨hTimeρ, hBallρ⟩ := hFit t₀ x₀ hzTop ρ hρ (hρR.trans hRRfit)
    have hQP : Q ⊆ P := by
      change Q ⊆ cylinder s Ω (1 / 2)
      rw [← centeredCylinder_zero_eq]
      exact prod_mono hTimeρ (inter_subset_inter_right Ω hBallρ)
    have hρ8 : ρ ≤ 1 / 8 := (hρR.trans hR16).trans (by norm_num)
    have hVol := hDensity x₀ (subset_closure hx.1) hx.2 t₀ ρ hρ hρ8
    obtain ⟨hW, _, hΦ⟩ := hMass ρ hρ hρR
    refine ⟨hQP, hVol, hW, ?_⟩
    have hMin : min (s - k) (-η) = -η := min_eq_right (by linarith only [hk, hη])
    change morreyExcess s σ Ω t₀ x₀ ρ u ≤ Cm * ρ ^ (p + min (s - k) (-η)) *
      (M.toReal + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal +
        (mixedLpNorm q r I E f).toReal) at hΦ
    rw [hMin, ← sub_eq_add_neg] at hΦ
    have hWΦ : (∫ z in Q, |u z| / boundaryDistance Ω z.2 ^ s) ≤ morreyExcess s σ Ω t₀ x₀ ρ u := by
      have hℓ : 0 < max ρ (boundaryDistance Ω x₀) := hρ.trans_le (le_max_left _ _)
      exact le_add_of_nonneg_right (by positivity)
    have hData : M.toReal + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal +
        (mixedLpNorm q r I E f).toReal ≤ (1 + Cb) * N := by
      have h := add_le_add (add_le_add (le_refl M.toReal) hSTReal) (ENNReal.toReal_mono hF.ne hFE)
      refine h.trans ?_
      dsimp only [L, N]
      nlinarith only [mul_nonneg hCb.le (ENNReal.toReal_nonneg (a := F))]
    exact (hWΦ.trans (hΦ.trans (mul_le_mul_of_nonneg_left hData (by positivity)))).trans_eq
      (by dsimp only [A]; ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
