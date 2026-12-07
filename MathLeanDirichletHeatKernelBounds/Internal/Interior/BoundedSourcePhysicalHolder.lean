/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BoundedSourceOscillationIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BoundedSourceRecentering
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicOscillationRepresentative

/-! The bounded-forcing interior parabolic Hölder estimate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A translation-invariant time-independent equation with bounded
forcing has an interior Hölder representative up to the terminal time.
The estimate measures the original forcing and exterior tail at their
physical radius. -/
theorem publicWeak_bounded_source_physical_holder_closedTop_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hαmax : α < min (2 * s) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u f : SpaceTime d → ℝ) (M T F : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ F →
        let I := Ioo (t₀ - R ^ (2 * s)) t₀
        let D := ball x₀ (2 * R)
        let A := M + T + R ^ (2 * s) * F
        IsWeakSolution s (fun _ => K₀) I D u f →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |u z| ≤ M) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I, tail s R x₀ u t ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |f z| ≤ F) →
        let S := Ioc (t₀ - (1 / 2) * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 2)
        ∃ v : SpaceTime d → ℝ, ContinuousOn v S ∧ u =ᵐ[volume.restrict S] v ∧
          (∀ z ∈ S, |v z| ≤ C * A) ∧
          ∀ z ∈ S, ∀ w ∈ S,
            |v z - v w| ≤ C * A *
              ((‖z.2 - w.2‖ / R) ^ α + (|z.1 - w.1| / R ^ (2 * s)) ^ (α / (2 * s))) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨r, E, C₀, hr, hr₄, hE, _, hC₀, hDecay⟩ :=
    exists_bounded_source_oscillation_decay (d := d) hs hs₁ hds hlower hupper hα hαmax
  obtain ⟨θ, B, hθ, _, hB, hCenter⟩ := exists_bounded_source_recentering hd hs hE
  let C₁ := (2 * (C₀ * B) / r ^ α) / θ ^ α
  let C := C₀ * B + C₁
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC : 0 < C := add_pos (mul_pos hC₀ hB) hC₁
  have hr₁ : r < 1 := hr₄.trans_lt (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro K₀ hK hTrans t₀ x₀ R hR u f M T F hM hT hF I D A hu hLocal hTail hSource S
  have hA : 0 ≤ A := add_nonneg (add_nonneg hM hT) (mul_nonneg (Real.rpow_nonneg hR.le _) hF)
  by_cases hAzero : A = 0
  · have hMzero : M = 0 := by
      change M + T + R ^ (2 * s) * F = 0 at hAzero
      linarith only [hAzero, hM, hT, mul_nonneg (Real.rpow_nonneg hR.le (2 * s)) hF]
    have hFit : Ioo (t₀ - (1 / 2) * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 2) ⊆ I ×ˢ D := by
      apply Set.prod_mono
      · apply Ioo_subset_Ioo _ le_rfl
        change t₀ - R ^ (2 * s) ≤ t₀ - (1 / 2) * R ^ (2 * s)
        linarith only [Real.rpow_nonneg hR.le (2 * s)]
      · exact ball_subset_ball (by linarith only [hR])
    refine ⟨fun _ => 0, continuousOn_const, ?_, ?_, ?_⟩
    · change u =ᵐ[volume.restrict
        (Ioc (t₀ - (1 / 2) * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 2))] fun _ => 0
      rw [← spacetime_volume_restrict_Ioo_eq_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hFit hLocal] with z hz
      exact abs_eq_zero.mp (le_antisymm (hz.trans_eq hMzero) (abs_nonneg _))
    · intro z hz
      simp only [abs_zero, hAzero, mul_zero, le_refl]
    · intro z hz w hw
      simp only [sub_self, abs_zero, hAzero, mul_zero, zero_mul, le_refl]
  let ρ := θ * R
  let N := B * A
  have hρ : 0 < ρ := mul_pos hθ hR
  have hN : 0 < N := mul_pos hB (lt_of_le_of_ne hA (Ne.symm hAzero))
  have hC₀N : 0 ≤ C₀ * N := mul_nonneg hC₀.le hN.le
  have hAll (z : SpaceTime d) (hz : z ∈ S) : ∃ c : ℝ, |c| ≤ C₀ * N ∧
      ∀ n : ℕ, let Rn := ρ * r ^ n
        ∀ᵐ p ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (z.1 - Rn ^ (2 * s)) z.1 ×ˢ ball z.2 (2 * Rn)),
          |u p - c| ≤ (C₀ * N) * (r ^ α) ^ n := by
    let J := Ioo (z.1 - ρ ^ (2 * s)) z.1
    let U := ball z.2 (2 * ρ)
    obtain ⟨hJI, hUD, hLoc, hT, hF⟩ :=
      hCenter t₀ x₀ R hR u f M T F hM hT hF hLocal hTail hSource z hz
    have hTweak := IsWeakSolution.restrict_time s (fun _ => K₀) I J D u f hu isOpen_Ioo hJI
    have hWeak := IsWeakSolution.restrict_space s (fun _ => K₀) J D U u f hTweak isOpen_ball hUD
    exact hDecay K₀ hK hTrans z.1 z.2 ρ N hρ hN u f hWeak hLoc hT hF
  classical
  let v (z : SpaceTime d) := if hz : z ∈ S then Classical.choose (hAll z hz) else 0
  have hHeight (z : SpaceTime d) (hz : z ∈ S) : |v z| ≤ C₀ * N := by
    simpa only [v, dite_eq_left hz] using (Classical.choose_spec (hAll z hz)).1
  have hOsc (z : SpaceTime d) (hz : z ∈ S) (n : ℕ) :
      let Rn := ρ * r ^ n
      ∀ᵐ p ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (z.1 - Rn ^ (2 * s)) z.1 ×ˢ ball z.2 (2 * Rn)),
        |u p - v z| ≤ (C₀ * N) * (r ^ α) ^ n := by
    simpa only [v, dite_eq_left hz] using (Classical.choose_spec (hAll z hz)).2 n
  obtain ⟨hCont, hAE, hPair⟩ := parabolic_representative_of_geometric_oscillation
    hs hα hr hr₁ hρ hC₀N (ball x₀ (R / 2)) isOpen_ball u v hHeight hOsc
  have hC₀Le : C₀ * B ≤ C := le_add_of_nonneg_right hC₁.le
  refine ⟨v, hCont, hAE, ?_, ?_⟩
  · intro z hz
    exact (hHeight z hz).trans ((mul_assoc _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right hC₀Le hA))
  · intro z hz w hw
    have hZR : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
    have hθp : 0 < θ ^ (2 * s) := Real.rpow_pos_of_pos hθ _
    have hp : 0 < 2 * s := by positivity
    have hSpatial :
        (‖z.2 - w.2‖ / ρ) ^ α = (‖z.2 - w.2‖ / R) ^ α / θ ^ α := by
      rw [show ‖z.2 - w.2‖ / ρ = (‖z.2 - w.2‖ / R) / θ by dsimp only [ρ]; ring]
      rw [Real.div_rpow (div_nonneg (norm_nonneg _) hR.le) hθ.le]
    have hTime :
        (|z.1 - w.1| / ρ ^ (2 * s)) ^ (α / (2 * s)) =
          (|z.1 - w.1| / R ^ (2 * s)) ^ (α / (2 * s)) / θ ^ α := by
      rw [show ρ ^ (2 * s) = θ ^ (2 * s) * R ^ (2 * s) from Real.mul_rpow hθ.le hR.le,
        show |z.1 - w.1| / (θ ^ (2 * s) * R ^ (2 * s)) =
          (|z.1 - w.1| / R ^ (2 * s)) / θ ^ (2 * s) by ring]
      rw [Real.div_rpow (div_nonneg (abs_nonneg _) hZR.le) hθp.le, ← Real.rpow_mul hθ.le,
        show 2 * s * (α / (2 * s)) = α by field_simp [hp.ne']]
    have h := hPair z hz w hw
    rw [hSpatial, hTime] at h
    refine h.trans_eq (show _ = C₁ * A *
      ((‖z.2 - w.2‖ / R) ^ α + (|z.1 - w.1| / R ^ (2 * s)) ^ (α / (2 * s))) by
        dsimp only [C₁, N]
        ring) |>.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hC₀.le hB.le)) hA)
      (add_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _)
        (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hZR.le) _))

end MathLeanDirichletHeatKernelBounds.Internal.Interior
