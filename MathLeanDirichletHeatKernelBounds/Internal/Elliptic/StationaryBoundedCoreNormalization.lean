/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryExpansionAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! The exact dilation and amplitude normalization for a stationary boundary
problem with bounded forcing. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A centered physical cap of radius at most one with the same bound on
the stationary profile and source gives the normalized unit problem. -/
theorem stationary_normalize_bounded_origin_cap
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (hTrans : ∀ x y a, K (x + a) (y + a) = K x y)
    (Ω : Set (Space d)) (R : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1)
    (u f : Space d → ℝ) (M : ℝ) (hM : 0 < M) :
    let I := Ioo (-(R ^ (2 * s))) (0 : ℝ)
    let D := Ω ∩ ball (0 : Space d) R
    IsWeakSolution s (fun _ => K) I D (fun z => u z.2) (fun z => f z.2) →
    u =ᵐ[volume.restrict (ball (0 : Space d) R \ Ω)] 0 →
    ContinuousOn u (ball (0 : Space d) R) →
    (∀ x, |u x| ≤ M) →
    (∀ᵐ x ∂volume.restrict D, |f x| ≤ M) →
    let K₁ := fun x y => ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (R • x) (R • y)
    let Ω₁ : Set (Space d) := {x | R • x ∈ Ω}
    let v := fun x => M⁻¹ * u (R • x)
    let h := fun x => (R ^ (2 * s) / M) * f (R • x)
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    IsEllipticKernel s lower upper (fun _ : ℝ => K₁) ∧
      (∀ x y a, K₁ (x + a) (y + a) = K₁ x y) ∧
      ContinuousOn v B ∧ (∀ x, |v x| ≤ 1) ∧
      IsWeakSolution s (fun _ => K₁) J (Ω₁ ∩ B) (fun z => v z.2) (fun z => h z.2) ∧
      ((fun z : SpaceTime d => v z.2) =ᵐ[volume.restrict (J ×ˢ (B \ Ω₁))] 0) ∧
      (∀ᵐ z ∂volume.restrict (J ×ˢ (Ω₁ ∩ B)), |h z.2| ≤ 1) := by
  intro I D hu huZero huCont huBound hfBound K₁ Ω₁ v h J B
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let A := spatialAffine (0 : Space d) R hR O
  have hA (x : Space d) : A x = R • x := by
    simp [A, O, spatialAffine_apply]
  have hA₀ : A 0 = 0 := by rw [hA, smul_zero]
  have hPreBall : A ⁻¹' ball (0 : Space d) R = B := by
    have hBall := spatialAffine_preimage_ball (0 : Space d) R hR O (0 : Space d) 1
    change A ⁻¹' ball (A 0) (R * 1) = B at hBall
    rwa [hA₀, mul_one] at hBall
  have hPreΩ : A ⁻¹' Ω = Ω₁ := by
    ext x
    simp only [mem_preimage, hA, Ω₁, mem_ofPred_eq]
  have hPreD : A ⁻¹' D = Ω₁ ∩ B := by
    change A ⁻¹' (Ω ∩ ball (0 : Space d) R) = _
    rw [preimage_inter, hPreΩ, hPreBall]
  have hPreZ : A ⁻¹' (ball (0 : Space d) R \ Ω) = B \ Ω₁ := by
    rw [preimage_sdiff, hPreΩ, hPreBall]
  have hI : timeAffine 0 R s hR ⁻¹' I = J := by
    have hTime := timeAffine_preimage_backwardInterval 0 R s hR
    simpa only [backwardInterval, zero_sub] using hTime
  have hKernel : energyFormScaledKernel (fun _ : ℝ => K) s 0 (0 : Space d)
      R hR O = (fun _ => K₁) := by
    funext t x y
    change ENNReal.ofReal _ * K (A x) (A y) = _
    rw [hA, hA]
  obtain ⟨hK₁, hTrans₁⟩ := stationary_affine_kernel_data K hK hTrans (0 : Space d) R hR O
  have hKData : IsEllipticKernel s lower upper (fun _ : ℝ => K₁) ∧
      (∀ x y a, K₁ (x + a) (y + a) = K₁ x y) := by
    change IsEllipticKernel s lower upper (energyFormScaledKernel (fun _ : ℝ => K)
      s 0 (0 : Space d) R hR O) at hK₁
    rw [hKernel] at hK₁
    refine ⟨hK₁, ?_⟩
    intro x y a
    have hx := hTrans₁ x y a
    change ENNReal.ofReal _ * K (A (x + a)) (A (y + a)) =
      ENNReal.ofReal _ * K (A x) (A y) at hx
    rw [hA, hA, hA, hA] at hx
    exact hx
  have hFit : MapsTo A B (ball (0 : Space d) R) := by
    intro x hx
    rw [← hPreBall] at hx
    exact hx
  have hVCont : ContinuousOn v B := by
    have hCont := (huCont.comp A.continuous.continuousOn hFit).const_mul M⁻¹
    simpa only [Function.comp_apply, hA] using hCont
  have hVBound (x : Space d) : |v x| ≤ 1 := by
    change |M⁻¹ * u (R • x)| ≤ 1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le)]
    exact (mul_le_mul_of_nonneg_left (huBound _) (inv_nonneg.mpr hM.le)).trans_eq
      (inv_mul_cancel₀ hM.ne')
  have hWeak := IsWeakSolution.rescale hd s hs (fun _ => K) I D
    (fun z => u z.2) (fun z => f z.2) hu 0 (0 : Space d) R M hR hM O
  change IsWeakSolution s (energyFormScaledKernel (fun _ : ℝ => K) s 0 (0 : Space d) R hR O)
    (timeAffine 0 R s hR ⁻¹' I) (A ⁻¹' D) (fun z => M⁻¹ * u (A z.2))
    (fun z => (R ^ (2 * s) / M) * f (A z.2)) at hWeak
  rw [hI, hPreD, hKernel] at hWeak
  have hvWeak : IsWeakSolution s (fun _ => K₁) J (Ω₁ ∩ B)
      (fun z => v z.2) (fun z => h z.2) := by
    simpa only [hA, v, h] using hWeak
  have hZPull : ∀ᵐ x ∂volume.restrict (B \ Ω₁), u (R • x) = 0 := by
    have he := spatialAffine_ae_pull (0 : Space d) R hR O (ball (0 : Space d) R \ Ω) huZero
    change (∀ᵐ x ∂volume.restrict (A ⁻¹' (ball (0 : Space d) R \ Ω)), u (A x) = 0) at he
    rw [hPreZ] at he
    simpa only [hA] using he
  have hZero : (fun z : SpaceTime d => v z.2) =ᵐ[volume.restrict (J ×ˢ (B \ Ω₁))] 0 := by
    rw [spacetime_restrict_eq_prod]
    have hZ : ∀ᵐ x ∂volume.restrict (B \ Ω₁), v x = 0 := by
      filter_upwards [hZPull] with x hx
      change M⁻¹ * u (R • x) = 0
      rw [hx, mul_zero]
    exact Measure.quasiMeasurePreserving_snd.ae hZ
  have hFPull : ∀ᵐ x ∂volume.restrict (Ω₁ ∩ B), |f (R • x)| ≤ M := by
    have he := spatialAffine_ae_pull (0 : Space d) R hR O D hfBound
    change (∀ᵐ x ∂volume.restrict (A ⁻¹' D), |f (A x)| ≤ M) at he
    rw [hPreD] at he
    simpa only [hA] using he
  have hSource : ∀ᵐ z ∂volume.restrict (J ×ˢ (Ω₁ ∩ B)), |h z.2| ≤ 1 := by
    rw [spacetime_restrict_eq_prod]
    have hh : ∀ᵐ x ∂volume.restrict (Ω₁ ∩ B), |h x| ≤ 1 := by
      filter_upwards [hFPull] with x hx
      have hD : 0 ≤ R ^ (2 * s) / M := div_nonneg (Real.rpow_nonneg hR.le _) hM.le
      change |(R ^ (2 * s) / M) * f (R • x)| ≤ 1
      rw [abs_mul, abs_of_nonneg hD]
      exact (mul_le_mul_of_nonneg_left hx hD).trans
        ((div_mul_cancel₀ _ hM.ne').trans_le (Real.rpow_le_one hR.le hR₁ (by positivity)))
    exact Measure.quasiMeasurePreserving_snd.ae hh
  exact ⟨hKData.1, hKData.2, hVCont, hVBound, hvWeak, hZero, hSource⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
