/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundedPatchDepth
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicHomogeneousL1Cutoff

/-! The homogeneous solution has a subcritical depth bound from its mass and tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- On the inner closed-top cylinder the original unit solution has one
continuous representative with both the local height and depth-power bounds. -/
theorem parabolic_homogeneous_unit_depth_rep_exists
    {d : ℕ} (hd : 0 < d) {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ), x₀ ∈ ball (0 : Space d) (1 / 2) → 0 < R → R ≤ 1 →
      let D := {x : Space d | x₀ + R • x ∈ Ω}
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := Ioo (-1 : ℝ) 0
        let B := ball (0 : Space d) 1
        let S := Ioc (-((1 / 16 : ℝ) ^ (2 * s))) 0 ×ˢ
          (D ∩ ball (0 : Space d) (1 / 16))
        let M := (eLpNorm u 1 (volume.restrict (I ×ˢ B))).toReal
        IsWeakSolution s (fun _ => K) I (D ∩ B) u 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 →
        (∀ᵐ t ∂volume.restrict I, tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal T) →
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn S u v ∧
          (∀ z ∈ S, |v z| ≤ C * (M + T)) ∧
          ∀ z ∈ S, |v z| ≤ C * (M + T) * boundaryDistance D z.2 ^ β := by
  let E := frontier Ω ∩ closedBall (0 : Space d) 1
  have hE : IsCompact E := (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset
    (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  obtain ⟨A₀, hA₀, hCut⟩ :=
    parabolic_homogeneous_unit_l1_cutoff_exists hd hs hs₁ hds hlower hupper
  obtain ⟨C₀, hC₀, hDepth⟩ :=
    parabolic_bounded_patch_depth_rep_exists hd hs hs₁ hds hlower hupper hα hβ₀ hβ
      Ω hΩ hΩc E hE inter_subset_left
  let C := max A₀ (C₀ * A₀)
  refine ⟨C, hA₀.trans_le (le_max_left _ _), ?_⟩
  intro x₀ R hx₀ hR hR₁ D K hK hTrans u T hT I B S M hu hZero hTail
  let X := spatialAffine x₀ R hR (LinearIsometryEquiv.refl ℝ (Space d))
  have hX (x : Space d) : X x = x₀ + R • x := by
    simp only [X, spatialAffine_apply, LinearIsometryEquiv.coe_refl, id_eq]
  have hPre : D = X ⁻¹' Ω := by ext x; change _ ↔ X x ∈ Ω; rw [hX]; rfl
  have hD : IsOpen D := hPre.symm ▸ hΩ.1.preimage X.continuous
  have hPatch (y : Space d) (hy : y ∈ frontier D ∩ ball (0 : Space d) (1 / 8)) :
      x₀ + R • y ∈ E := by
    have hfront : y ∈ frontier D := hy.1
    rw [hPre, ← X.preimage_frontier, mem_preimage, hX] at hfront
    have hd₀ : ‖x₀‖ < 1 / 2 := mem_ball_zero_iff.mp hx₀
    have hdy : ‖y‖ < 1 / 8 := mem_ball_zero_iff.mp hy.2
    have he := norm_add_le x₀ (R • y)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at he
    refine ⟨hfront, mem_closedBall_zero_iff.mpr (he.trans ?_)⟩
    have hsmall := mul_le_of_le_one_left (norm_nonneg y) hR₁
    linarith only [hsmall, hd₀, hdy]
  let J := backwardInterval s 0 (1 / 2)
  let U := ball (0 : Space d) (1 / 2)
  let B₀ := ball (0 : Space d) (1 / 4)
  let w := ((univ : Set ℝ) ×ˢ U).indicator u
  let f (z : SpaceTime d) := ∫ y in Uᶜ, u (z.1, y) * (K z.2 y).toReal
  let A := A₀ * (M + T)
  have hMass : 0 ≤ M + T := add_nonneg ENNReal.toReal_nonneg hT
  have hA : 0 ≤ A := mul_nonneg hA₀.le hMass
  obtain ⟨hw, hBound, hF, hwZero⟩ := hCut D hD K hK u T hT hu hZero hTail
  have hSmall : S ⊆ (univ : Set ℝ) ×ˢ U :=
    prod_mono (subset_univ _) (inter_subset_right.trans (ball_subset_ball (by norm_num)))
  have hSmeas : MeasurableSet S :=
    measurableSet_Ioc.prod (hD.measurableSet.inter measurableSet_ball)
  have hSamePoint : EqOn u w S := fun z hz => (indicator_of_mem (hSmall hz) u).symm
  have hSame : u =ᵐ[volume.restrict S] w := hSamePoint.aeEq_restrict hSmeas
  by_cases hApos : 0 < A
  · obtain ⟨v, hv, hV, hVD⟩ := hDepth x₀ R hR hR₁ hPatch K hK hTrans w f A hApos
      hw (ae_restrict_of_ae_restrict_of_subset
        (prod_mono_right (sdiff_subset_sdiff_left (ball_subset_ball (by norm_num)))) hwZero)
      hBound hF
    have hC₁ : A ≤ C * (M + T) := mul_le_mul_of_nonneg_right (le_max_left _ _) hMass
    have hC₂ : C₀ * A ≤ C * (M + T) := by
      rw [show C₀ * A = (C₀ * A₀) * (M + T) from (mul_assoc ..).symm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hMass
    exact ⟨v, ⟨hv.1, hSame.trans hv.2⟩, fun z hz => (hV z hz).trans hC₁,
      fun z hz => (hVD z hz).trans (mul_le_mul_of_nonneg_right hC₂
        (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _))⟩
  · have hAeq : A = 0 := le_antisymm (le_of_not_gt hApos) hA
    let Q := Ioo (-((1 / 16 : ℝ) ^ (2 * s))) 0 ×ˢ (D ∩ ball (0 : Space d) (1 / 16))
    have hQ : Q ⊆ J ×ˢ (univ : Set (Space d)) := by
      apply prod_mono _ (subset_univ _)
      apply Ioo_subset_Ioo_left
      rw [show (0 : ℝ) - (1 / 2 : ℝ) ^ (2 * s) = -((1 / 2 : ℝ) ^ (2 * s)) by ring]
      exact neg_le_neg (Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity))
    have hwAE : w =ᵐ[volume.restrict S] 0 := by
      have he := ae_restrict_of_ae_restrict_of_subset hQ hBound
      have hMeasure : (volume : Measure (SpaceTime d)).restrict Q = volume.restrict S :=
        spacetime_volume_restrict_Ioo_eq_Ioc _ _ _
      rw [hMeasure] at he
      filter_upwards [he] with z hz
      change |w z| ≤ A at hz
      rw [hAeq] at hz
      exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
    have hC : 0 ≤ C := hA₀.le.trans (le_max_left _ _)
    refine ⟨0, ⟨continuousOn_const, hSame.trans hwAE⟩, ?_, ?_⟩
    · intro z _
      simp only [Pi.zero_apply, abs_zero]
      exact mul_nonneg hC hMass
    · intro z _
      simp only [Pi.zero_apply, abs_zero]
      exact mul_nonneg (mul_nonneg hC hMass) (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
