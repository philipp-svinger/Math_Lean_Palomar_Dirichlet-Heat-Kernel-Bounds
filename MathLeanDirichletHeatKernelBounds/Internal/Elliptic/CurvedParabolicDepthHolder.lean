/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CurvedParabolicDepthData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BoundedSourcePhysicalHolder

/-! Curved-domain interior Hölder control at the ordinary boundary-depth scale. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A boundary power estimate and the original forcing and tail bounds give
the unnormalized parabolic Hölder modulus at each interior depth scale. -/
theorem parabolic_curved_depth_holder_closedTop_exists_oneSixteenth
    {d : ℕ} {s lower upper κ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hκ : 0 < κ) (hκs : κ ≤ s) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (H : Set (Space d)), IsOpen H → (0 : Space d) ∈ frontier H →
      ∀ (u f : SpaceTime d → ℝ),
        let I := Ioo (-1 : ℝ) 0
        let J₀ := Ioo (-1 / 2 : ℝ) 0
        IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u f →
        ∀ (A T L : ℝ), 0 ≤ A → 0 ≤ T → 0 ≤ L →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J₀ ×ˢ ball (0 : Space d) (1 / 16)),
          |u z| ≤ A * boundaryDistance H z.2 ^ κ) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          weightedTailNorm s (fun y => u (t, y)) ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
        ∀ x ∈ H ∩ ball (0 : Space d) (1 / 32), ∀ t₀ ∈ Ioc (-1 / 4 : ℝ) 0,
          let R := θ * boundaryDistance H x
          let Q := Ioc (t₀ - (1 / 2) * R ^ (2 * s)) t₀ ×ˢ ball x (R / 2)
          ∃ v : SpaceTime d → ℝ, ContinuousOn v Q ∧ u =ᵐ[volume.restrict Q] v ∧
            ∀ z ∈ Q, ∀ w ∈ Q,
              |v z - v w| ≤ C * (A + T + L) *
                (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s))) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hκmax : κ < min (2 * s) 1 := lt_min
    (hκs.trans_lt (by linarith only [hs])) (hκs.trans_lt hs₁)
  obtain ⟨θ, B, hθ, hθ₈, hB, hData⟩ := parabolic_curved_depth_closedTop_data_exists_oneSixteenth
    hd hs hs₁ hκ hκs
  obtain ⟨C, hC, hInterior⟩ := Interior.publicWeak_bounded_source_physical_holder_closedTop_exists
    (d := d) hs hs₁ hds hlower hupper hκ hκmax
  let D := max (2 * B) 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨θ, C * D, hθ, hθ₈, mul_pos hC hD, ?_⟩
  intro K₀ hK hTrans H hH h₀ u f I J₀ hu A T L hA hT hL hPower hTail hf x hx t₀ ht₀ R Q
  obtain ⟨hR, hWeak, hMass, ⟨hTailPoint, _⟩, hF, hFScale⟩ :=
    hData H hH h₀ (fun _ => K₀) u f hu A T L hA hT hL hPower hTail hf x hx t₀ ht₀
  let M := B * (A + T) * R ^ κ
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨v, hv, hRep, _, hHolder⟩ :=
    hInterior K₀ hK hTrans t₀ x R hR u f M M L hM hM hL hWeak hMass hTailPoint hF
  refine ⟨v, hv, hRep, ?_⟩
  intro z hz w hw
  let p := ‖z.2 - w.2‖
  let q := |z.1 - w.1|
  have hκR : 0 < R ^ κ := Real.rpow_pos_of_pos hR _
  have hTwoS : 0 < 2 * s := by positivity
  have hWeight : 0 ≤ (p / R) ^ κ + (q / R ^ (2 * s)) ^ (κ / (2 * s)) :=
    add_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _)
      (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hR.le _)) _)
  have hCost : M + M + R ^ (2 * s) * L ≤ D * (A + T + L) * R ^ κ := by
    calc
      _ ≤ M + M + L * R ^ κ := add_le_add le_rfl hFScale
      _ = ((2 * B) * (A + T) + L) * R ^ κ := by dsimp only [M]; ring
      _ ≤ (D * (A + T) + D * L) * R ^ κ :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hA hT))
            ((one_mul L).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL))) hκR.le
      _ = _ := by rw [← mul_add]
  have hSpace : R ^ κ * (p / R) ^ κ = p ^ κ := by
    rw [Real.div_rpow (norm_nonneg _) hR.le, mul_comm (R ^ κ), div_mul_cancel₀ _ hκR.ne']
  have hTime : R ^ κ * (q / R ^ (2 * s)) ^ (κ / (2 * s)) = q ^ (κ / (2 * s)) := by
    rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
      show 2 * s * (κ / (2 * s)) = κ by field_simp [hTwoS.ne'], mul_comm (R ^ κ),
      div_mul_cancel₀ _ hκR.ne']
  calc
    _ ≤ C * (M + M + R ^ (2 * s) * L) *
        ((p / R) ^ κ + (q / R ^ (2 * s)) ^ (κ / (2 * s))) := hHolder z hz w hw
    _ ≤ C * (D * (A + T + L) * R ^ κ) *
        ((p / R) ^ κ + (q / R ^ (2 * s)) ^ (κ / (2 * s))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCost hC.le) hWeight
    _ = C * D * (A + T + L) * (R ^ κ * ((p / R) ^ κ + (q / R ^ (2 * s)) ^ (κ / (2 * s)))) := by ring
    _ = _ := by rw [mul_add (R ^ κ), hSpace, hTime]

/-- The same depth estimate when the boundary height is available on the larger ball. -/
theorem parabolic_curved_depth_holder_closedTop_exists
    {d : ℕ} {s lower upper κ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hκ : 0 < κ) (hκs : κ ≤ s) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (H : Set (Space d)), IsOpen H → (0 : Space d) ∈ frontier H →
      ∀ (u f : SpaceTime d → ℝ),
        let I := Ioo (-1 : ℝ) 0
        let J₀ := Ioo (-1 / 2 : ℝ) 0
        IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u f →
        ∀ (A T L : ℝ), 0 ≤ A → 0 ≤ T → 0 ≤ L →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J₀ ×ˢ ball (0 : Space d) (1 / 8)),
          |u z| ≤ A * boundaryDistance H z.2 ^ κ) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          weightedTailNorm s (fun y => u (t, y)) ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
        ∀ x ∈ H ∩ ball (0 : Space d) (1 / 32), ∀ t₀ ∈ Ioc (-1 / 4 : ℝ) 0,
          let R := θ * boundaryDistance H x
          let Q := Ioc (t₀ - (1 / 2) * R ^ (2 * s)) t₀ ×ˢ ball x (R / 2)
          ∃ v : SpaceTime d → ℝ, ContinuousOn v Q ∧ u =ᵐ[volume.restrict Q] v ∧
            ∀ z ∈ Q, ∀ w ∈ Q,
              |v z - v w| ≤ C * (A + T + L) *
                (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s))) := by
  obtain ⟨θ, C, hθ, hθ₈, hC, hSmall⟩ := parabolic_curved_depth_holder_closedTop_exists_oneSixteenth
    (d := d) hs hs₁ hds hlower hupper hκ hκs
  refine ⟨θ, C, hθ, hθ₈, hC, ?_⟩
  intro K₀ hK hTrans H hH h₀ u f I J₀ hu A T L hA hT hL hPow hTail hf
  have hPowSmall := ae_restrict_of_ae_restrict_of_subset
    (prod_mono subset_rfl (ball_subset_ball (by norm_num :
      (1 / 16 : ℝ) ≤ 1 / 8))) hPow
  exact hSmall K₀ hK hTrans H hH h₀ u f hu A T L hA hT hL hPowSmall hTail hf

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
