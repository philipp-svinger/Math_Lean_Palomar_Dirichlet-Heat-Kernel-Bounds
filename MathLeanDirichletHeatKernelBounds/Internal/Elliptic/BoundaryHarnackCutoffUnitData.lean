/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffBoundedData
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryAffineData
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedKernelHolder
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! Normalize the actual three-term cutoff decomposition on one common inner
unit patch for the boundary Harnack argument. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

private theorem scaled_source_le
    {A B : ℝ≥0∞} {R β : ℝ}
    (hR₀ : 0 ≤ R) (hR₁ : R ≤ 1) (hβ : 0 ≤ β)
    (hScale : A = ENNReal.ofReal (R ^ β) * B) : A ≤ B := by
  have hPow : R ^ β ≤ 1 := Real.rpow_le_one hR₀ hR₁ hβ
  have hFactor : ENNReal.ofReal (R ^ β) ≤ 1 := ENNReal.ofReal_le_one.mpr hPow
  rw [hScale]
  calc
    ENNReal.ofReal (R ^ β) * B ≤ 1 * B := mul_le_mul' hFactor le_rfl
    _ = B := one_mul B

private theorem scaled_cutoff_data
    {X X' Y Ysmall G : ℝ≥0∞} {R β L : ℝ}
    (hR₀ : 0 ≤ R) (hR₁ : R ≤ 1) (hβ : 0 ≤ β)
    (hheight : X' ≤ X) (hx : X < ∞) (hmono : Ysmall ≤ Y) (hy : Y < ∞)
    (hscale : G = ENNReal.ofReal (R ^ β) * Ysmall)
    (hsum : X.toReal + Y.toReal ≤ L) :
    X' < ∞ ∧ G < ∞ ∧ X'.toReal + G.toReal ≤ L := by
  have hG := (scaled_source_le hR₀ hR₁ hβ hscale).trans hmono
  exact ⟨hheight.trans_lt hx, hG.trans_lt hy,
    (add_le_add (ENNReal.toReal_mono hx.ne hheight) (ENNReal.toReal_mono hy.ne hG)).trans hsum⟩

private theorem centered_spatial_affine_mem_ball
    {d : ℕ} {R r a : ℝ} (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    {x : Space d} (hx : x ∈ ball 0 r) (ha : R * r ≤ a) :
    spatialAffine 0 R hR O x ∈ ball 0 a := by
  have hdist : dist (spatialAffine 0 R hR O x) 0 = R * dist x 0 := by
    simpa only [spatialAffine_apply, map_zero, smul_zero, zero_add] using
      spatialAffine_dist 0 R hR O x 0
  rw [mem_ball, hdist]
  exact (mul_lt_mul_of_pos_left (mem_ball.mp hx) hR).trans_le ha

/-- The original unit cutoff decomposition, transported by one fixed affine
map of radius `1/2`. The three normalized equations use the same rescaled
patched kernel. Their source exponents remain `(q,r)` for the residual and
`(p,∞)` for each correction. -/
theorem boundary_harnack_cutoff_unit_data_exists
    {d : ℕ} {s σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) :
    ∃ Cpatch C : ℝ, 0 < Cpatch ∧ 0 < C ∧
      s < 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q) ∧
      s < 2 * s - ((d : ℝ) * invExponent ⊤ + 2 * s * invExponent p) ∧
      let Λ := max upper (Cpatch * upper)
      let J := Ioo (-1 : ℝ) 0
      let I := backwardInterval s 0 (6 / 9)
      let B := ball (0 : Space d) (6 / 9)
      let U := ball (0 : Space d) (7 / 9)
      let _E := Ω ∩ B
      let D := Ω ∩ ball (0 : Space d) 1
      let _μ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
      IsHolderKernelOn s σ upper (cylinder s univ 1) K →
        let Kp := patchedKernel K s lower upper hlower hupper
        let R := (1 / 2 : ℝ)
        let O := LinearIsometryEquiv.refl ℝ (Space d)
        let X := spatialAffine 0 R (by norm_num : 0 < (1 / 2 : ℝ)) O
        let P := spacetimeAffine 0 0 R s (by norm_num : 0 < (1 / 2 : ℝ)) O
        let Ω₁ := X ⁻¹' Ω
        let K₁ := rescaleKernel Kp s 0 0 R (by norm_num : 0 < (1 / 2 : ℝ)) O
        let J₁ := Ioo (-1 : ℝ) 0
        let B₁ := ball (0 : Space d) 1
        IsEllipticKernel s lower Λ K₁ ∧
        IsHolderKernelOn s σ Λ (J₁ ×ˢ univ) K₁ ∧
        ∀ (u f : SpaceTime d → ℝ),
          let T := tailTimeNorm p J s (1 / 2) 0 u
          let F := mixedLpNorm q r J D f
          let N := eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) + T + F
          let F₁ : SpaceTime d → ℝ := fun z => exteriorCutoffSource K U 0 u z.1 z.2
          let F₂ : SpaceTime d → ℝ := fun z => u z *
            ∫ y in Uᶜ, (Kp z.1 z.2 y).toReal - (K z.1 z.2 y).toReal
          let D₁ := Ω₁ ∩ B₁
          let G₀ : SpaceTime d → ℝ := fun z => R ^ (2 * s) * f (P z)
          let G₁ : SpaceTime d → ℝ := fun z => R ^ (2 * s) * F₁ (P z)
          let G₂ : SpaceTime d → ℝ := fun z => R ^ (2 * s) * F₂ (P z)
          IsWeakSolution s K J D u f →
          u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
          T < ∞ → F < ∞ →
          N < ∞ ∧
          ∃ V₁ W₁ W₂ : SpaceTime d → ℝ,
            IsWeakSolution s K₁ J₁ D₁ V₁ G₀ ∧
            IsWeakSolution s K₁ J₁ D₁ W₁ G₁ ∧
            IsWeakSolution s K₁ J₁ D₁ W₂ G₂ ∧
            V₁ =ᵐ[volume.restrict (J₁ ×ˢ (B₁ \ Ω₁))] 0 ∧
            W₁ =ᵐ[volume.restrict (J₁ ×ˢ (B₁ \ Ω₁))] 0 ∧
            W₂ =ᵐ[volume.restrict (J₁ ×ˢ (B₁ \ Ω₁))] 0 ∧
            eLpNorm V₁ ∞ (volume.restrict (J₁ ×ˢ univ)) < ∞ ∧
            mixedLpNorm q r J₁ D₁ G₀ < ∞ ∧
            eLpNorm W₁ ∞ (volume.restrict (J₁ ×ˢ univ)) < ∞ ∧
            mixedLpNorm p ∞ J₁ D₁ G₁ < ∞ ∧
            eLpNorm W₂ ∞ (volume.restrict (J₁ ×ˢ univ)) < ∞ ∧
            mixedLpNorm p ∞ J₁ D₁ G₂ < ∞ ∧
            ((eLpNorm V₁ ∞ (volume.restrict (J₁ ×ˢ univ))).toReal +
              (mixedLpNorm q r J₁ D₁ G₀).toReal ≤ C * N.toReal) ∧
            ((eLpNorm W₁ ∞ (volume.restrict (J₁ ×ˢ univ))).toReal +
              (mixedLpNorm p ∞ J₁ D₁ G₁).toReal ≤ C * N.toReal) ∧
            ((eLpNorm W₂ ∞ (volume.restrict (J₁ ×ˢ univ))).toReal +
              (mixedLpNorm p ∞ J₁ D₁ G₂).toReal ≤ C * N.toReal) ∧
            (∀ z : SpaceTime d, z.2 ∈ B₁ → V₁ z + W₁ z + W₂ z = u (P z)) := by
  obtain ⟨Cpatch, hCpatch, hPatch⟩ := patchedKernel_elliptic_holder_global
    (d := d) hs hs₁ hσ hσs
  obtain ⟨Cb, hCb, hData⟩ := sharp_cutoff_bounded_data_exists
    hs hs₁ hds hlower hupper hp.le hq hr hGap Ω hΩ
  have hs₂ : 0 < 2 * s := by positivity
  have hBetaQRgt : s < 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q) := by
    linarith only [hGap]
  have hInvLe : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp.le
  have hInvStrict : p⁻¹ < (2 : ℝ≥0∞)⁻¹ :=
    lt_of_le_of_ne hInvLe (fun h => hp.not_ge (ENNReal.inv_le_inv.mp h.ge))
  have hTwo : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by norm_num
  have hpInv : invExponent p < 1 / 2 := by
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top hTwo hInvLe) hTwo).2 hInvStrict
    simpa [invExponent] using h
  have hBetaPgt : s < 2 * s - ((d : ℝ) * invExponent ⊤ + 2 * s * invExponent p) := by
    simp only [invExponent_top, mul_zero, zero_add]
    have hpMul := mul_lt_mul_of_pos_left hpInv hs₂
    nlinarith only [hpMul]
  refine ⟨Cpatch, Cb, hCpatch, hCb, hBetaQRgt, hBetaPgt, ?_⟩
  intro Λ J I B U E D μ K hK hKH Kp R O X P Ω₁ K₁ J₁ B₁
  have hUpper : 0 < upper := hlower.trans_le hupper
  have hΛupper : upper ≤ Λ := le_max_left _ _
  have hΛnonneg : 0 ≤ Λ := hUpper.le.trans hΛupper
  have hKHunit : IsHolderKernelOn s σ upper (J ×ˢ ball (0 : Space d) 1) K := by
    simpa only [cylinder, univ_inter, Real.one_rpow, J] using hKH
  obtain ⟨hKp, hKpHolderJ⟩ := hPatch lower upper hlower hupper K hK hKHunit
  have hKpΛ : IsEllipticKernel s lower Λ Kp := by
    refine ⟨hKp.1, hKp.2.1, ?_⟩
    intro t x y hxy
    obtain ⟨hlo, hhi⟩ := hKp.2.2 t x y hxy
    refine ⟨hlo, hhi.trans ?_⟩
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hΛupper
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hIJ : I ⊆ J := by
    have h := Real.rpow_le_one (by norm_num : (0 : ℝ) ≤ 6 / 9)
      (by norm_num : (6 / 9 : ℝ) ≤ 1) hs₂.le
    exact Ioo_subset_Ioo (by linarith only [h]) le_rfl
  have hKpΛHolderI : IsHolderKernelOn s σ Λ (I ×ˢ univ) Kp := by
    intro t x y hx hy hxy τ hτ h hh
    refine (hKpHolderJ t x y ⟨hIJ hx.1, mem_univ _⟩ ⟨hIJ hy.1, mem_univ _⟩
      hxy τ hτ h hh).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _)))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hR : 0 < R := by norm_num [R]
  have hR₁ : R ≤ 1 := by norm_num [R]
  have hK₁ : IsEllipticKernel s lower Λ K₁ := IsEllipticKernel.rescale hKpΛ 0 0 R hR O
  let Ihalf := backwardInterval s 0 R
  have hIhalf : Ihalf ⊆ I := backwardInterval_subset
    (sub_le_sub_left (Real.rpow_le_rpow (by norm_num [R])
      (by norm_num [R]) hs₂.le) _) le_rfl
  have hBhalf : ball (0 : Space d) R ⊆ B := ball_subset_ball (by norm_num [R])
  have hDhalf : Ω ∩ ball (0 : Space d) R ⊆ E :=
    inter_subset_inter_right Ω hBhalf
  have hK₁Holder' := IsHolderKernelOn.rescale hKpΛHolderI hs hσ hΛnonneg
    0 0 R hR hR₁ O
  have hTimeHalf : (timeAffine 0 R s hR) ⁻¹' Ihalf = J₁ :=
    timeAffine_preimage_backwardInterval 0 R s hR
  have hFullHalf : P ⁻¹' (Ihalf ×ˢ (univ : Set (Space d))) = J₁ ×ˢ univ := by
    change (timeAffine 0 R s hR ⁻¹' Ihalf) ×ˢ
      (X ⁻¹' (univ : Set (Space d))) = _
    rw [hTimeHalf, preimage_univ]
  have hFullSub : J₁ ×ˢ (univ : Set (Space d)) ⊆
      P ⁻¹' (I ×ˢ (univ : Set (Space d))) := by
    rw [← hFullHalf]
    exact preimage_mono (Set.prod_mono hIhalf (le_rfl :
      (univ : Set (Space d)) ⊆ univ))
  have hK₁Holder : IsHolderKernelOn s σ Λ (J₁ ×ˢ univ) K₁ := by
    intro t x y hx hy hxy τ hτ h hh
    exact hK₁Holder' t x y (hFullSub hx) (hFullSub hy) hxy τ hτ h hh
  refine ⟨hK₁, hK₁Holder, ?_⟩
  intro u f T F N F₁ F₂ D₁ G₀ G₁ G₂ hu huZero hT hF
  have hd : 0 < d := by exact_mod_cast (lt_trans hs₂ hds)
  obtain ⟨w₁, w₂, hw₁, hw₂, hv, hExt, hvZero, hSum, hN, hMv, hM₁, hM₂,
    hFI, hF₁, hF₂, hvData, hData₁, hData₂⟩ := hData K hK u f hu huZero hT hF
  let v : SpaceTime d → ℝ := fun z =>
    U.indicator (fun x => u (z.1, x)) z.2 - w₁ z - w₂ z
  have hZeroW₁ : w₁ =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet))] with z hz
    apply (hExt z.1 z.2 ?_).1
    intro hE
    exact hz.2.2 hE.1
  have hZeroW₂ : w₂ =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet))] with z hz
    apply (hExt z.1 z.2 ?_).2
    intro hE
    exact hz.2.2 hE.1
  obtain ⟨hVweak, _, _, hVzero, hVheight, hVscale⟩ :=
    sharp_boundary_affine_data_on_region hd hs hσ hΛnonneg Ω hΩ I B Kp hKpΛ
      0 0 R hR hR₁ O q r v f hIhalf hBhalf hKpΛHolderI hv hvZero hMv
  obtain ⟨hW₁weak, _, _, hW₁zero, hW₁height, hW₁scale⟩ :=
    sharp_boundary_affine_data_on_region hd hs hσ hΛnonneg Ω hΩ I B Kp hKpΛ
      0 0 R hR hR₁ O p ⊤ w₁ F₁ hIhalf hBhalf hKpΛHolderI hw₁ hZeroW₁ hM₁
  obtain ⟨hW₂weak, _, _, hW₂zero, hW₂height, hW₂scale⟩ :=
    sharp_boundary_affine_data_on_region hd hs hσ hΛnonneg Ω hΩ I B Kp hKpΛ
      0 0 R hR hR₁ O p ⊤ w₂ F₂ hIhalf hBhalf hKpΛHolderI hw₂ hZeroW₂ hM₂
  let V₁ : SpaceTime d → ℝ := fun z => v (P z)
  let W₁ : SpaceTime d → ℝ := fun z => w₁ (P z)
  let W₂ : SpaceTime d → ℝ := fun z => w₂ (P z)
  have hBetaV := hs.trans hBetaQRgt
  have hBetaP := hs.trans hBetaPgt
  obtain ⟨hVheightFin, hG₀Fin, hBoundV⟩ :=
    scaled_cutoff_data hR.le hR₁ hBetaV.le hVheight hMv
      (frozen_mixed_source_norm_mono q r hIhalf hDhalf hv.2.2.2.2.1) hFI hVscale hvData
  obtain ⟨hW₁heightFin, hG₁Fin, hBoundW₁⟩ :=
    scaled_cutoff_data hR.le hR₁ hBetaP.le hW₁height hM₁
      (frozen_mixed_source_norm_mono p ⊤ hIhalf hDhalf hw₁.2.2.2.2.1) hF₁ hW₁scale hData₁
  obtain ⟨hW₂heightFin, hG₂Fin, hBoundW₂⟩ :=
    scaled_cutoff_data hR.le hR₁ hBetaP.le hW₂height hM₂
      (frozen_mixed_source_norm_mono p ⊤ hIhalf hDhalf hw₂.2.2.2.2.1) hF₂ hW₂scale hData₂
  have hPball (z : SpaceTime d) (hz : z.2 ∈ B₁) : (P z).2 ∈ U :=
    centered_spatial_affine_mem_ball hR O hz (by norm_num [R])
  have hIdentity : ∀ z : SpaceTime d, z.2 ∈ B₁ →
      V₁ z + W₁ z + W₂ z = u (P z) := by
    intro z hz
    simpa only [V₁, W₁, W₂] using hSum (P z) (hPball z hz)
  refine ⟨hN, ?_⟩
  refine ⟨V₁, W₁, W₂, hVweak, hW₁weak, hW₂weak,
    hVzero, hW₁zero, hW₂zero,
    hVheightFin, hG₀Fin, hW₁heightFin, hG₁Fin, hW₂heightFin, hG₂Fin,
    hBoundV, hBoundW₁, hBoundW₂, hIdentity⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
