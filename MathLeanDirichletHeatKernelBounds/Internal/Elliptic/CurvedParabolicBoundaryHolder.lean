/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CurvedParabolicDepthHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicDepthPairs
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicDepthRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicModulusContinuity

/-! The boundary Hölder transfer from a distance-power upper bound. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The boundary power estimate yields an actual parabolic Hölder
representative on the smaller closed-top cap, including zero exterior
values. The physical forcing and the weighted time tail are retained. -/
theorem parabolic_boundary_holder_of_boundary_power_exists_oneSixteenth
    {d : ℕ} {s lower upper κ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hκ : 0 < κ) (hκs : κ ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (H : Set (Space d)), IsOpen H → (0 : Space d) ∈ frontier H →
      ∀ (u f : SpaceTime d → ℝ),
        let I := Ioo (-1 : ℝ) 0
        let J₀ := Ioo (-1 / 2 : ℝ) 0
        IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u f →
        u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
        ∀ (A T L : ℝ), 0 ≤ A → 0 ≤ T → 0 ≤ L →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J₀ ×ˢ ball (0 : Space d) (1 / 16)),
          |u z| ≤ A * boundaryDistance H z.2 ^ κ) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          weightedTailNorm s (fun y => u (t, y)) ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
        let S := Ioc (-1 / 4 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 32)
        ∃ v : SpaceTime d → ℝ, ContinuousOn v S ∧ u =ᵐ[volume.restrict S] v ∧
          (∀ z ∈ S, z.2 ∉ H → v z = 0) ∧
          (∀ z ∈ S, |v z| ≤ A * boundaryDistance H z.2 ^ κ) ∧
          ∀ z ∈ S, ∀ w ∈ S,
            |v z - v w| ≤ C * (A + T + L) *
              (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s))) := by
  obtain ⟨θ, B, hθ, _, hB, hDepth⟩ :=
    parabolic_curved_depth_holder_closedTop_exists_oneSixteenth (d := d) hs hs₁ hds hlower hupper
      hκ hκs
  obtain ⟨D, hD, hPair⟩ := parabolic_pair_bound_of_boundary_depth (d := d) hs hκ hθ
  let C := 1 + B + D
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp only [C]; linarith only [hB, hD]
  refine ⟨C, hC, ?_⟩
  intro K₀ hK hTrans H hH h₀ u f I J₀ hu hZero A T L hA hT hL hPow hTail hf S
  let P := H ∩ ball (0 : Space d) (1 / 32)
  let Q := Ioc (-1 / 4 : ℝ) 0 ×ˢ P
  let R (x : Space d) := θ * boundaryDistance H x
  have hP : IsOpen P := hH.inter isOpen_ball
  have hComplement : Hᶜ.Nonempty := by
    rw [hH.frontier_eq] at h₀
    exact ⟨0, h₀.2⟩
  have hR (x : Space d) (hx : x ∈ P) : 0 < R x :=
    mul_pos hθ (boundaryDistance_pos hH hComplement hx.1)
  let M := A + T + L
  have hM : 0 ≤ M := add_nonneg (add_nonneg hA hT) hL
  have hAM : A ≤ M := (le_add_of_nonneg_right hT).trans (le_add_of_nonneg_right hL)
  have hLocal (x : Space d) (hx : x ∈ P) (t : ℝ) (ht : t ∈ Ioc (-1 / 4 : ℝ) 0) :
      let Qxt := Ioc (t - (1 / 2) * (R x) ^ (2 * s)) t ×ˢ ball x (R x / 2)
      ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn Qxt u v ∧
        ∀ z ∈ Qxt, ∀ w ∈ Qxt,
          |v z - v w| ≤ (B * M) * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s))) := by
    obtain ⟨v, hCont, hRep, hLoc⟩ :=
      hDepth K₀ hK hTrans H hH h₀ u f hu A T L hA hT hL hPow hTail hf x hx t ht
    exact ⟨v, ⟨hCont, hRep⟩, hLoc⟩
  obtain ⟨w, hw, hwLocal⟩ := parabolic_depth_representative_exists P hP R hR u hLocal
  let wHeight (z : SpaceTime d) := A * boundaryDistance H z.2 ^ κ
  have hHeightCont : Continuous wHeight :=
    continuous_const.mul ((Real.continuous_rpow_const hκ.le).comp
      ((continuous_infDist_pt Hᶜ).comp continuous_snd))
  have hHeight : ∀ z ∈ Q, |w z| ≤ wHeight z := by
    have hPowQ : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q, |u z| ≤ wHeight z := by
      change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioc (-1 / 4 : ℝ) 0 ×ˢ P), |u z| ≤ wHeight z
      rw [← spacetime_volume_restrict_Ioo_eq_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono (Ioo_subset_Ioo (by norm_num) le_rfl)
          (inter_subset_right.trans (ball_subset_ball (by norm_num)))) hPow
    have hMax : (fun z => max |w z| (wHeight z)) =ᵐ[volume.restrict Q] wHeight := by
      filter_upwards [hw.2, hPowQ] with z hEq hBound
      rw [← hEq, max_eq_right hBound]
    have hEq := Measure.eqOn_of_ae_eq hMax (hw.1.abs.sup hHeightCont.continuousOn)
      hHeightCont.continuousOn (closedTop_prod_subset_closure_interior (-1 / 4) 0 P hP)
    exact fun z hz => max_eq_right_iff.mp (hEq hz)
  have hwPair := hPair H P (-1 / 4) 0 A (B * M) hA (mul_nonneg hB.le hM)
    w hHeight hwLocal
  classical
  let v (z : SpaceTime d) := if z.2 ∈ H then w z else 0
  have hQSub : Q ⊆ S := prod_mono_right inter_subset_right
  have hHeightV (z : SpaceTime d) (hz : z ∈ S) : |v z| ≤ wHeight z := by
    by_cases h : z.2 ∈ H
    · simpa only [v, ite_eq_left h] using hHeight z ⟨hz.1, ⟨h, hz.2⟩⟩
    · rw [show v z = 0 from ite_eq_right h, abs_zero]
      exact mul_nonneg hA (Real.rpow_nonneg (boundaryDistance_nonneg H _) _)
  have hAE : u =ᵐ[volume.restrict S] v := by
    have hU : S = Q ∪ (Ioc (-1 / 4 : ℝ) 0 ×ˢ (ball (0 : Space d) (1 / 32) \ H)) := by
      ext z
      constructor
      · intro hz
        by_cases h : z.2 ∈ H
        · exact Or.inl ⟨hz.1, ⟨h, hz.2⟩⟩
        · exact Or.inr ⟨hz.1, ⟨hz.2, h⟩⟩
      · rintro (hz | hz)
        · exact hQSub hz
        · exact ⟨hz.1, hz.2.1⟩
    rw [hU]
    apply (ae_restrict_union_iff _ _ _).mpr
    constructor
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hP.measurableSet), hw.2] with z hz hEq
      rw [hEq]
      exact (show v z = w z from ite_eq_left hz.2.1).symm
    · rw [← spacetime_volume_restrict_Ioo_eq_Ioc]
      have hSub : Ioo (-1 / 4 : ℝ) 0 ×ˢ (ball (0 : Space d) (1 / 32) \ H) ⊆
          I ×ˢ (ball 0 1 \ H) := Set.prod_mono (Ioo_subset_Ioo (by norm_num) le_rfl)
        (sdiff_subset_sdiff (ball_subset_ball (by norm_num)) Subset.rfl)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hZero,
        ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_ball.diff hH.measurableSet))]
        with z hz hm
      exact hz.trans (show v z = 0 from ite_eq_right hm.2.2).symm
  have hBudget : B * M + A * D ≤ C * M := by
    calc
      _ ≤ B * M + M * D := add_le_add le_rfl (mul_le_mul_of_nonneg_right hAM hD.le)
      _ = (B + D) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hM
  have hOneBudget : A ≤ C * M := hAM.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC₁ hM)
  have hExteriorPair (z w' : SpaceTime d) (hz : z ∈ S) (he : w'.2 ∉ H) :
      |v z - v w'| ≤ C * M * (‖z.2 - w'.2‖ ^ κ + |z.1 - w'.1| ^ (κ / (2 * s))) := by
    rw [show v w' = 0 from ite_eq_right he, sub_zero]
    have hDist := boundaryDistance_le_add_dist H z.2 w'.2
    rw [boundaryDistance_zero_of_compl he, zero_add, dist_eq_norm] at hDist
    calc
      _ ≤ A * boundaryDistance H z.2 ^ κ := hHeightV z hz
      _ ≤ A * ‖z.2 - w'.2‖ ^ κ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (boundaryDistance_nonneg H _) hDist hκ.le) hA
      _ ≤ C * M * ‖z.2 - w'.2‖ ^ κ := mul_le_mul_of_nonneg_right hOneBudget (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (mul_nonneg hC.le hM)
  have hFinal (z : SpaceTime d) (hz : z ∈ S) (w' : SpaceTime d) (hw' : w' ∈ S) :
      |v z - v w'| ≤ C * M * (‖z.2 - w'.2‖ ^ κ + |z.1 - w'.1| ^ (κ / (2 * s))) := by
    by_cases he : w'.2 ∈ H
    · by_cases hi : z.2 ∈ H
      · rw [show v z = w z from ite_eq_left hi, show v w' = w w' from ite_eq_left he]
        exact (hwPair z ⟨hz.1, hi, hz.2⟩ w' ⟨hw'.1, he, hw'.2⟩).trans
          (mul_le_mul_of_nonneg_right hBudget (by positivity))
      · simpa only [abs_sub_comm (v w'), norm_sub_rev w'.2 z.2, abs_sub_comm w'.1 z.1]
          using hExteriorPair w' z hw' hi
    · exact hExteriorPair z w' hz he
  exact ⟨v, continuousOn_of_parabolic_modulus hκ (div_pos hκ (by positivity)) hFinal, hAE,
    fun z _ hz => ite_eq_right hz, hHeightV, hFinal⟩

/-- The same depth estimate when the boundary height is available on the larger ball. -/
theorem parabolic_boundary_holder_of_boundary_power_exists
    {d : ℕ} {s lower upper κ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hκ : 0 < κ) (hκs : κ ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (H : Set (Space d)), IsOpen H → (0 : Space d) ∈ frontier H →
      ∀ (u f : SpaceTime d → ℝ),
        let I := Ioo (-1 : ℝ) 0
        let J₀ := Ioo (-1 / 2 : ℝ) 0
        IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u f →
        u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
        ∀ (A T L : ℝ), 0 ≤ A → 0 ≤ T → 0 ≤ L →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J₀ ×ˢ ball (0 : Space d) (1 / 8)),
          |u z| ≤ A * boundaryDistance H z.2 ^ κ) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          weightedTailNorm s (fun y => u (t, y)) ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
        let S := Ioc (-1 / 4 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 32)
        ∃ v : SpaceTime d → ℝ, ContinuousOn v S ∧ u =ᵐ[volume.restrict S] v ∧
          (∀ z ∈ S, z.2 ∉ H → v z = 0) ∧
          (∀ z ∈ S, |v z| ≤ A * boundaryDistance H z.2 ^ κ) ∧
          ∀ z ∈ S, ∀ w ∈ S,
            |v z - v w| ≤ C * (A + T + L) *
              (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s))) := by
  obtain ⟨C, hC, hSmall⟩ := parabolic_boundary_holder_of_boundary_power_exists_oneSixteenth
    (d := d) hs hs₁ hds hlower hupper hκ hκs
  refine ⟨C, hC, ?_⟩
  intro K₀ hK hTrans H hH h₀ u f I J₀ hu hZero A T L hA hT hL hPow hTail hf
  have hPowSmall := ae_restrict_of_ae_restrict_of_subset
    (prod_mono subset_rfl (ball_subset_ball (by norm_num :
      (1 / 16 : ℝ) ≤ 1 / 8))) hPow
  exact hSmall K₀ hK hTrans H hH h₀ u f hu hZero A T L hA hT hL hPowSmall hTail hf

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
