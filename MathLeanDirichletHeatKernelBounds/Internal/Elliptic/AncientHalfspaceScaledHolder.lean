/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceParabolicHolder
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicHalfspaceDilation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AncientCylinderGrowthTail
import Mathlib.Tactic.Ring

/-! The scaled flat boundary estimate for ancient solutions of subcritical
polynomial growth. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- For each radius, pull the actual ancient equation to the unit cap and
then push its continuous representative and joint estimate back. The
coefficient is structural and the radius factor is exactly R to γ−s. -/
theorem parabolic_flat_halfspace_scaled_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 ≤ γ) (hγ₂ : γ < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x | 0 < inner ℝ x ν}
      ∀ (u : SpaceTime d → ℝ),
      (∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
        (H ∩ ball (0 : Space d) R) u 0) →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ Hᶜ)] 0 →
      ∀ M : ℝ, 0 ≤ M →
      (∀ R : ℝ, 1 ≤ R →
        eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
          ENNReal.ofReal (M * R ^ γ)) →
      ∀ R : ℝ, 1 ≤ R →
      let Q := Ioo (-(R ^ (2 * s) / 8)) 0 ×ˢ ball (0 : Space d) (R / 32)
      ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn Q u v ∧
        (∀ z ∈ Q, inner ℝ z.2 ν ≤ 0 → v z = 0) ∧
        ∀ z ∈ Q, ∀ w ∈ Q, |v z - v w| ≤ C * M * R ^ (γ - s) *
          (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ)) := by
  obtain ⟨A, hA, hHolder⟩ := parabolic_homogeneous_flat_halfspace_holder_exists
    hd hs hs₁ hlower hupper
  obtain ⟨B, hB, hGlobalTail⟩ := ancient_cylinder_growth_dilated_weighted_tail_exists
    hd hs hγ hγ₂
  refine ⟨A * (1 + B), mul_pos hA (by positivity), ?_⟩
  intro K₀ hK htrans ν hν H u hu hZero M hM hGrowth R hR Q
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRT : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR₀ _
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine 0 (0 : Space d) R s hR₀ O
  let S := spatialAffine (0 : Space d) R hR₀ O
  let I := Ioo (-(R ^ (2 * s))) 0
  let I₁ := Ioo (-1 : ℝ) 0
  let Q₁ := Ioo (-1 / 8 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 32)
  let Kᵣ : Space d → Space d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (R • x) (R • y)
  let uᵣ : SpaceTime d → ℝ := fun z => u (R ^ (2 * s) * z.1, R • z.2)
  have hS (x : Space d) : S x = R • x := zero_add _
  have hS₀ : S (0 : Space d) = 0 := by rw [hS, smul_zero]
  have hP (z : SpaceTime d) : P z = (R ^ (2 * s) * z.1, R • z.2) := by
    change (timeAffine 0 R s hR₀ z.1, S z.2) = _
    rw [timeAffine_apply, zero_add, hS]
  have hExtSub : I ×ˢ (ball (0 : Space d) R \ H) ⊆ Iio (0 : ℝ) ×ˢ Hᶜ :=
    fun _ hz => ⟨hz.1.2, hz.2.2⟩
  have hExterior : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 R \ H))] 0 :=
    ae_restrict_of_ae_restrict_of_subset hExtSub hZero
  obtain ⟨hKᵣ, hTrᵣ, hWeakᵣ, hZᵣ⟩ :=
    parabolic_halfspace_origin_dilation_data hd hs K₀ hK htrans ν R hR₀ u (hu R hR) hExterior
  let Mᵣ := M * R ^ γ
  let Tᵣ := B * M * R ^ γ
  have hMᵣ : 0 ≤ Mᵣ := mul_nonneg hM (Real.rpow_nonneg hR₀.le _)
  have hTᵣ : 0 ≤ Tᵣ := mul_nonneg (mul_nonneg hB.le hM) (Real.rpow_nonneg hR₀.le _)
  have hScaleAmp : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I₁ ×ˢ ball (0 : Space d) (3 / 4)), |uᵣ z| ≤ Mᵣ := by
    let Qp := cylinder s (univ : Set (Space d)) R
    have hSub : I₁ ×ˢ ball (0 : Space d) (3 / 4) ⊆ P ⁻¹' Qp := by
      intro z hz
      change P z ∈ Qp
      rw [hP]
      change (R ^ (2 * s) * z.1, R • z.2) ∈ I ×ˢ (univ ∩ ball (0 : Space d) R)
      have ht := mul_lt_mul_of_pos_left hz.1.1 hRT
      rw [mul_neg_one] at ht
      refine ⟨⟨ht, mul_neg_of_pos_of_neg hRT hz.1.2⟩, mem_univ _, mem_ball.mpr ?_⟩
      have hx : ‖z.2‖ < 1 := (by simpa only [mem_ball, dist_zero_right] using hz.2 :
          ‖z.2‖ < 3 / 4).trans (by norm_num)
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR₀]
      exact mul_lt_of_lt_one_right hR₀ hx
    have hAbs : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qp, |u z| ≤ Mᵣ := by
      filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict Qp)] with z hz
      rw [← ofReal_norm, Real.norm_eq_abs] at hz
      exact (ENNReal.ofReal_le_ofReal_iff hMᵣ).mp
        (hz.trans (eLpNormEssSup_le_eLpNorm_top.trans (hGrowth R hR)))
    have hPBound := ae_restrict_of_ae_restrict_of_subset hSub
      (spacetimeAffine_ae_pull 0 0 R s hR₀ O Qp hAbs)
    change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I₁ ×ˢ ball (0 : Space d) (3 / 4)), |u (P z)| ≤ Mᵣ at hPBound
    simpa only [hP, uᵣ] using hPBound
  obtain ⟨v₁, hRep₁, hZ₁, hBound₁⟩ := hHolder Kᵣ hKᵣ hTrᵣ ν hν uᵣ hWeakᵣ hZᵣ
    Mᵣ Tᵣ hMᵣ hTᵣ hScaleAmp (hGlobalTail u M hM hGrowth R hR)
  have hAinv : timeAffine 0 R s hR₀ ⁻¹' Ioo (-(R ^ (2 * s) / 8)) 0 =
      Ioo (-1 / 8 : ℝ) 0 := by
    ext t
    simp only [mem_preimage, mem_Ioo, timeAffine_apply, zero_add]
    have hFirst : -(R ^ (2 * s) / 8) = R ^ (2 * s) * (-1 / 8) := by ring
    have hSecond : R ^ (2 * s) * t < 0 ↔ t < 0 := by
      constructor
      · intro h
        by_contra! ht
        exact (not_lt_of_ge (mul_nonneg hRT.le ht)) h
      · exact mul_neg_of_pos_of_neg hRT
    rw [hFirst, mul_lt_mul_iff_right₀ hRT, hSecond]
  have hSinv : S ⁻¹' ball (0 : Space d) (R / 32) = ball (0 : Space d) (1 / 32) := by
    have h := spatialAffine_preimage_ball (0 : Space d) R hR₀ O (0 : Space d) (1 / 32)
    change S ⁻¹' ball (S (0 : Space d)) (R * (1 / 32)) = ball (0 : Space d) (1 / 32) at h
    simpa only [hS₀, mul_one_div] using h
  have hPre : P ⁻¹' Q = Q₁ := by
    change (timeAffine 0 R s hR₀ ⁻¹' Ioo (-(R ^ (2 * s) / 8)) 0) ×ˢ
      (S ⁻¹' ball (0 : Space d) (R / 32)) = Q₁
    rw [hAinv, hSinv]
  have hInvQ (z : SpaceTime d) (hz : z ∈ Q) : P.symm z ∈ Q₁ := by
    rw [← hPre]
    change P (P.symm z) ∈ Q
    rwa [P.apply_symm_apply]
  let v : SpaceTime d → ℝ := fun z => v₁ (P.symm z)
  have hRepV : IsContinuousRepresentativeOn Q u v := by
    refine ⟨hRep₁.1.comp P.symm.continuous.continuousOn hInvQ, ?_⟩
    have he : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (P ⁻¹' Q), u (P z) = v₁ z := by
      rw [hPre]
      have hUeq := hRep₁.2
      change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q₁, uᵣ z = v₁ z at hUeq
      simpa only [uᵣ, hP] using hUeq
    have he' := spacetimeAffine_ae_push 0 0 R s hR₀ O Q he
    filter_upwards [he'] with z hz
    change u (P (P.symm z)) = v₁ (P.symm z) at hz
    rwa [P.apply_symm_apply] at hz
  have hRP (z : SpaceTime d) : z = (R ^ (2 * s) * (P.symm z).1, R • (P.symm z).2) :=
    (P.apply_symm_apply z).symm.trans (hP _)
  have htScale (z : SpaceTime d) : z.1 = R ^ (2 * s) * (P.symm z).1 := congrArg Prod.fst (hRP z)
  have hxScale (z : SpaceTime d) : z.2 = R • (P.symm z).2 := congrArg Prod.snd (hRP z)
  refine ⟨v, hRepV, ?_, ?_⟩
  · intro z hz hZ
    apply hZ₁ (P.symm z) (hInvQ z hz)
    have hx : inner ℝ z.2 ν = R * inner ℝ (P.symm z).2 ν := by
      apply Eq.trans (congrArg (fun a : Space d => inner ℝ a ν) (hxScale z))
      exact real_inner_smul_left _ _ _
    rw [hx] at hZ
    by_contra! hp
    exact (not_lt_of_ge hZ) (mul_pos hR₀ hp)
  · intro z hz w hw
    have hSgap : ‖z.2 - w.2‖ ^ s = R ^ s * ‖(P.symm z).2 - (P.symm w).2‖ ^ s := by
      rw [hxScale z, hxScale w, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR₀,
        Real.mul_rpow hR₀.le (norm_nonneg _)]
    have hTgap : |z.1 - w.1| ^ (1 / 2 : ℝ) =
        R ^ s * |(P.symm z).1 - (P.symm w).1| ^ (1 / 2 : ℝ) := by
      rw [htScale z, htScale w, ← mul_sub, abs_mul, abs_of_pos hRT,
        Real.mul_rpow hRT.le (abs_nonneg _), ← Real.rpow_mul hR₀.le,
        show (2 * s) * (1 / 2 : ℝ) = s by ring]
    have hRp : R ^ (γ - s) * R ^ s = R ^ γ := by
      rw [← Real.rpow_add hR₀, sub_add_cancel]
    have he := hBound₁ (P.symm z) (hInvQ z hz) (P.symm w) (hInvQ w hw)
    refine he.trans_eq ?_
    rw [hSgap, hTgap, ← mul_add]
    dsimp only [Mᵣ, Tᵣ]
    rw [← hRp]
    ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
