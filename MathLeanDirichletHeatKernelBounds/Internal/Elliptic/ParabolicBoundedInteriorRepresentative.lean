/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryHeightNormalization
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConstantTailFormula
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NaturalForcedBaselineClosedTop

/-! The bounded cutoff also has a continuous representative away from the boundary. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem parabolic_bounded_interior_unit_representative
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hds : 2 * s < (d : ℝ)) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (hTrans : ∀ x y a, K (x + a) (y + a) = K x y)
    (u f : SpaceTime d → ℝ) :
    let I := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    IsWeakSolution s (fun _ => K) I B u f →
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), |u z| ≤ 1) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ B), |f z| ≤ 1) →
    ∃ v : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball 0 (1 / 8)) u v := by
  intro I B hWeak hBound hForce
  have h2s : 0 < 2 * s := by positivity
  let gamma := min s (1 / 2 : ℝ)
  have hGamma : 0 < gamma := lt_min hs (by norm_num)
  have hGammaMax : gamma < min (2 * s) 1 :=
    lt_min ((min_le_left _ _).trans_lt (by linarith only [hs]))
      ((min_le_right _ _).trans_lt (by norm_num))
  have hGap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using h2s
  obtain ⟨_, _, _, _, hInterior⟩ :=
    Interior.publicWeak_natural_forced_baseline_holder_closedTop_exists
      hd hs hs₁ hds hs (by linarith only [hs]) hlower hupper ∞ ∞ (by simp) (by simp)
      hGap gamma hGamma hGammaMax
  have hHolder : IsHolderKernelOn s s upper (cylinder s univ 1) (fun _ : ℝ => K) := by
    intro t x y _ _ _ τ _ a _
    simp only [hTrans, sub_self, abs_zero]
    have hu := hlower.le.trans hupper
    positivity
  have hf := hWeak.2.2.2.2.1.aemeasurable
  let F := hf.mk f
  have hNormF : mixedLpNorm ∞ ∞ I B f ≤ 1 := by
    rw [mixedLpNorm_congr_ae ∞ ∞ I B (u := f) (v := F) hf.ae_eq_mk]
    have hBoundF : ∀ᵐ z ∂volume.restrict (I ×ˢ B), |F z| ≤ 1 := by
      filter_upwards [hf.ae_eq_mk, hForce] with z he hb
      change f z = F z at he
      rwa [← he]
    have hFm : Measurable F := hf.measurable_mk
    rw [mixedLpNorm, eLpNorm_exponent_top
      (measurable_spatial_eLpNorm ∞ B F hFm).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [ae_slices_of_ae_spacetime_restrict hBoundF] with t ht
    have hFt : AEStronglyMeasurable (fun x : Space d => F (t, x)) (volume.restrict B) :=
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    simp only [eNorm_eq_self, eLpNorm_exponent_top hFt]
    have hNorm : ∀ᵐ x : Space d ∂volume.restrict B, ‖F (t, x)‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs] using ht
    simpa only [ENNReal.ofReal_one] using eLpNormEssSup_le_of_ae_bound hNorm
  have hTail : tailTimeNorm ∞ I s 1 (0 : Space d) u < ∞ := by
    let D := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
    have htBound : ∀ᵐ t ∂volume.restrict I, tail s 1 0 u t ≤ ENNReal.ofReal D := by
      filter_upwards [ae_slices_of_ae_spacetime_restrict hBound] with t ht
      have hb : tail s 1 0 u t ≤ tail s 1 (0 : Space d) (fun _ => (1 : ℝ)) t := by
        unfold tail
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        apply lintegral_mono_ae
        rw [Measure.restrict_univ] at ht
        filter_upwards [ae_restrict_of_ae ht] with x hx
        simp only [abs_one]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hx (by positivity))
      simpa only [tail_const_eq hd hs 1 one_pos 0 1 t, abs_one, one_mul, D] using hb
    have hu := hWeak.2.2.2.1.aemeasurable
    let U := hu.mk u
    have htEq : (fun t => tail s 1 0 u t) =ᵐ[volume.restrict I] fun t => tail s 1 0 U t := by
      filter_upwards [ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk] with t ht
      rw [Measure.restrict_univ] at ht
      exact tail_congr_ae s 1 0 t ht
    rw [tailTimeNorm, eLpNorm_exponent_top
      ((measurable_tail_time s 1 0 hu.measurable_mk).aestronglyMeasurable.congr htEq.symm)]
    exact (eLpNormEssSup_le_of_ae_eNorm_bound (by simpa only [eNorm_eq_self] using htBound)
      ).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨v, hv, _⟩ := hInterior (fun _ => K) hK hHolder u f hWeak
    (hNormF.trans_lt ENNReal.one_lt_top) 1 zero_le_one
    (ae_restrict_of_ae_restrict_of_subset (Set.prod_mono_right (subset_univ B)) hBound) hTail
  exact ⟨v, hv⟩

/-- A bounded forced comparison has a representative on a smaller cylinder
whose terminal time is the terminal time of the original weak problem. -/
theorem parabolic_bounded_interior_representative
    {d : ℕ} (hd : 0 < d) {s lower upper r A τ : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hds : 2 * s < (d : ℝ)) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hA : 0 < A)
    (y : Space d) (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (hTrans : ∀ x y a, K (x + a) (y + a) = K x y)
    (u f : SpaceTime d → ℝ) :
    let J := backwardInterval s τ r
    let B := ball y r
    IsWeakSolution s (fun _ => K) J B u f →
    (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |u z| ≤ A) →
    (∀ᵐ z ∂volume.restrict (J ×ˢ B), |f z| ≤ A) →
    ∃ v : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn
        (Ioc (τ - (1 / 4 : ℝ) * r ^ (2 * s)) τ ×ˢ ball y (r / 8)) u v := by
  intro J B hWeak hBound hF
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine τ y r s hr O
  have hZero : u =ᵐ[volume.restrict (J ×ˢ (B \ univ))] (0 : SpaceTime d → ℝ) := by
    simp [Filter.EventuallyEq]
  obtain ⟨hK₁, hT₁, hu₁, _, hBound₁, hF₁⟩ :=
    parabolic_bounded_translate_rescale_on_unit hd hs hr hr₁ hA y univ K hK hTrans u f
      (by simpa only [univ_inter] using hWeak) hZero hBound
      (by simpa only [univ_inter] using hF)
  let I := Ioo (-1 : ℝ) 0
  let B₁ := ball (0 : Space d) 1
  let S := Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)
  let Q := Ioc (τ - (1 / 4 : ℝ) * r ^ (2 * s)) τ ×ˢ ball y (r / 8)
  let K₁ (x z : Space d) := ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * K (r • x) (r • z)
  let u₁ (z : SpaceTime d) := A⁻¹ * u (P z)
  let f₁ (z : SpaceTime d) := (r ^ (2 * s) / A) * f (P z)
  have hSet : {x : Space d | y + r • x ∈ (univ : Set (Space d))} ∩ B₁ = B₁ := by simp
  change IsWeakSolution s (fun _ => K₁) I _ u₁ f₁ at hu₁
  change ∀ᵐ z ∂volume.restrict (I ×ˢ (_ ∩ B₁)), |f₁ z| ≤ 1 at hF₁
  rw [hSet] at hu₁ hF₁
  obtain ⟨w, hw⟩ := parabolic_bounded_interior_unit_representative hd hs hs₁ hds
    hlower hupper K₁ hK₁ hT₁ u₁ f₁ hu₁ hBound₁ hF₁
  have hSP : P '' S = Q := by
    have hProd : P '' S = (timeAffine τ r s hr '' Ioc (-(1 / 4 : ℝ)) 0) ×ˢ
        (spatialAffine y r hr O '' ball (0 : Space d) (1 / 8)) := Set.prod_image_image_eq.symm
    rw [hProd, timeAffine_image_Ioc, spatialAffine_image_ball]
    simp only [Q, timeAffine_apply, spatialAffine_apply, map_zero, smul_zero, add_zero,
      mul_zero, mul_neg, sub_eq_add_neg, div_eq_mul_inv, one_mul]
    rw [mul_comm (r ^ (2 * s)) (4 : ℝ)⁻¹]
  have hPre : P ⁻¹' Q = S := by rw [← hSP, preimage_image_eq _ P.injective]
  have hFit : MapsTo P.symm Q S := by
    intro z hz
    have hz' : P.symm z ∈ P ⁻¹' Q := by
      change P (P.symm z) ∈ Q
      rwa [P.apply_symm_apply]
    rwa [hPre] at hz'
  let v (z : SpaceTime d) := A * w (P.symm z)
  refine ⟨v, ⟨continuousOn_const.mul (hw.1.comp P.symm.continuous.continuousOn hFit), ?_⟩⟩
  have hEq : u₁ =ᵐ[volume.restrict (P ⁻¹' Q)] w := by rw [hPre]; exact hw.2
  have he := spacetimeAffine_ae_push τ y r s hr O Q hEq
  filter_upwards [he] with z hz
  change A⁻¹ * u (P (P.symm z)) = w (P.symm z) at hz
  change u z = A * w (P.symm z)
  rw [← hz, P.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
