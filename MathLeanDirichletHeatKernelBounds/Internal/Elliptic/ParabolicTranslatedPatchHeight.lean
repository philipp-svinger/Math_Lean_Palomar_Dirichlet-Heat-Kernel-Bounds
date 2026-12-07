/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryHeightNormalization
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicScaledPatchClosedTopHeight
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryExpansionAffineData

/-! Return the subcritical height of the original comparison at a translated cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The uniform cap height in local coordinates applies about a boundary
point of a previously rescaled domain. On the actual terminal slice the
bound is the subcritical power of the spatial distance to that point. -/
theorem parabolic_translated_patch_top_height_exists
    {d : ℕ} (hd : 0 < d) {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (E : Set (Space d)) (hE : IsCompact E) (hEfront : E ⊆ frontier Ω) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (x₀ : Space d) (R : ℝ), 0 < R → R ≤ 1 →
      let D := {x : Space d | x₀ + R • x ∈ Ω}
      ∀ (τ : ℝ) (y : Space d), x₀ + R • y ∈ E →
      ∀ (r A : ℝ), 0 < r → r ≤ 1 → 0 < A →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x z a, K (x + a) (z + a) = K x z) →
      ∀ (u f : SpaceTime d → ℝ),
        let J := backwardInterval s τ r
        let U := ball y r
        let Q := Ioc (τ - (r * δ) ^ (2 * s)) τ ×ˢ ball y (r * δ)
        IsWeakSolution s (fun _ => K) J (D ∩ U) u f →
        u =ᵐ[volume.restrict (J ×ˢ (U \ D))] 0 →
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |u z| ≤ A) →
        (∀ᵐ z ∂volume.restrict (J ×ˢ (D ∩ U)), |f z| ≤ A) →
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn Q u v ∧
          ∀ x ∈ ball y (r * δ), |v (τ, x)| ≤ (C * A) * (dist x y / r) ^ β := by
  obtain ⟨C, δ, hC, hδ, hδHalf, hHeight⟩ :=
    parabolic_scaled_patch_closed_top_height_almost_s_exists hd hs hs₁ hds
      hlower hupper hα hβ₀ hβ Ω hΩ E hE hEfront
  refine ⟨C, δ, hC, hδ, hδHalf, ?_⟩
  intro x₀ R hR hR₁ D τ y hy r A hr hr₁ hA K hK hTrans u f J U Q
    hu hZero hBound hF
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine τ y r s hr O
  let u₁ (z : SpaceTime d) := A⁻¹ * u (P z)
  let f₁ (z : SpaceTime d) := (r ^ (2 * s) / A) * f (P z)
  let S := Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ
  let K₁ (x z : Space d) := ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * K (r • x) (r • z)
  have hD : {x : Space d | y + r • x ∈ D} =
      {x : Space d | (x₀ + R • y) + (R * r) • x ∈ Ω} := by
    ext x
    change x₀ + R • (y + r • x) ∈ Ω ↔ _
    simp only [mem_ofPred_eq, smul_add, smul_smul, add_assoc]
  obtain ⟨hK₁, hTrans₁, hWeak₁, hZero₁, hBound₁, hF₁⟩ :=
    parabolic_bounded_translate_rescale_on_unit hd hs hr hr₁ hA y D K hK hTrans
      u f hu hZero hBound hF
  rw [hD] at hWeak₁ hZero₁ hF₁
  obtain ⟨w, hEq, _, hCont, _, hPoint⟩ := hHeight (x₀ + R • y) hy (R * r)
    (mul_pos hR hr) ((mul_le_of_le_one_right hR.le hr₁).trans hR₁) K₁ hK₁ hTrans₁ u₁ f₁
    hWeak₁ hZero₁ hBound₁ hF₁
  have hSP : P '' S = Q := spacetimeAffine_image_closed_top_cap τ y r hr O δ hδ.le
  have hPre : P ⁻¹' Q = S := by rw [← hSP, preimage_image_eq _ P.injective]
  have hFit : MapsTo P.symm Q S := by
    intro z hz
    rw [← hSP] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    simpa only [P.symm_apply_apply] using hp
  have hSub : Ioo (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ ⊆
      Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)) := by
    apply Set.prod_mono (Ioo_subset_Ioo_left (neg_le_neg ?_)) (subset_univ _)
    exact Real.rpow_le_one hδ.le (hδHalf.trans (by norm_num)) (by positivity)
  have hEq' : u₁ =ᵐ[volume.restrict (P ⁻¹' Q)] w := by
    have he := ae_restrict_of_ae_restrict_of_subset hSub hEq
    rw [spacetime_volume_restrict_Ioo_eq_Ioc] at he
    rwa [hPre]
  let v (z : SpaceTime d) := A * w (P.symm z)
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · exact continuousOn_const.mul (hCont.comp P.symm.continuous.continuousOn hFit)
  · have he := spacetimeAffine_ae_push τ y r s hr O Q hEq'
    filter_upwards [he] with z hz
    change A⁻¹ * u (P (P.symm z)) = w (P.symm z) at hz
    change u z = A * w (P.symm z)
    rw [← hz, P.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  · intro x hx
    let p := P.symm (τ, x)
    have hp : p ∈ S := hFit ⟨⟨sub_lt_self _ (Real.rpow_pos_of_pos (mul_pos hr hδ) _), le_rfl⟩, hx⟩
    have hTime : p.1 = 0 := by
      change (timeAffine τ r s hr).symm τ = 0
      simp only [timeAffine_symm_apply, sub_self, mul_zero]
    have hSpace : ‖p.2‖ = dist x y / r := by
      change ‖(spatialAffine y r hr O).symm x‖ = _
      simp only [spatialAffine_symm_apply, LinearIsometryEquiv.norm_map, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), dist_eq_norm, div_eq_inv_mul]
    have h := hPoint p hp
    rw [hTime, abs_zero, Real.zero_rpow (inv_ne_zero (mul_ne_zero (by norm_num) hs.ne')),
      max_eq_left (norm_nonneg _), hSpace] at h
    change |A * w p| ≤ (C * A) * (dist x y / r) ^ β
    rw [abs_mul, abs_of_pos hA, mul_comm C A, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hA.le

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
