/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BufferedTailSplit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Uniform initial budgets for smaller cylinders at all interior centers. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A fixed fraction of the parent radius fits at every center in the
smaller cylinder. The original exterior tail and local bound control
the recentered tail with structural constants. -/
theorem exists_bounded_source_recentering
    {d : ℕ} (hd : 0 < d) {s E : ℝ} (hs : 0 < s) (hE : 0 < E) :
    ∃ θ B : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < B ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u f : SpaceTime d → ℝ) (M T F : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ F →
        let I := Ioo (t₀ - R ^ (2 * s)) t₀
        let D := ball x₀ (2 * R)
        let N := B * (M + T + R ^ (2 * s) * F)
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |u z| ≤ M) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I, tail s R x₀ u t ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |f z| ≤ F) →
        ∀ z ∈ Ioc (t₀ - (1 / 2) * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 2),
          let ρ := θ * R
          let J := Ioo (z.1 - ρ ^ (2 * s)) z.1
          let U := ball z.2 (2 * ρ)
          J ⊆ I ∧ U ⊆ D ∧
          (∀ᵐ p ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ U), |u p| ≤ N) ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict J, tail s ρ z.2 u t ≤ ENNReal.ofReal N) ∧
          ∀ᵐ p ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ U),
            |f p| ≤ E * N / ρ ^ (2 * s) := by
  let p := 2 * s
  have hp : 0 < p := by dsimp only [p]; positivity
  let θ := min (1 / 8 : ℝ) ((1 / 4 : ℝ) ^ p⁻¹)
  have hθ : 0 < θ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hθ₈ : θ ≤ 1 / 8 := min_le_left _ _
  have hθp : θ ^ p ≤ 1 / 4 := by
    calc
      _ ≤ ((1 / 4 : ℝ) ^ p⁻¹) ^ p :=
        Real.rpow_le_rpow hθ.le (min_le_right _ _) hp.le
      _ = _ := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
        inv_mul_cancel₀ hp.ne', Real.rpow_one]
  let V := ((volume : Measure (Space d)) (ball 0 1)).toReal
  let A₁ := θ ^ (-(d : ℝ)) * V
  let A₂ := θ ^ p * (1 / 2 : ℝ) ^ (-((d : ℝ) + p))
  let B := 1 + A₁ + A₂ + E⁻¹
  have hA₁ : 0 ≤ A₁ := mul_nonneg (Real.rpow_nonneg hθ.le _) ENNReal.toReal_nonneg
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hInvE : 0 < E⁻¹ := inv_pos.mpr hE
  have hB : 0 < B := by dsimp only [B]; linarith only [hA₁, hA₂, hInvE]
  have hBOne : 1 ≤ B := by dsimp only [B]; linarith only [hA₁, hA₂, hInvE]
  have hBA₁ : A₁ ≤ B := by dsimp only [B]; linarith only [hA₂, hInvE]
  have hBA₂ : A₂ ≤ B := by dsimp only [B]; linarith only [hA₁, hInvE]
  have hBE : E⁻¹ ≤ B := by dsimp only [B]; linarith only [hA₁, hA₂]
  refine ⟨θ, B, hθ, hθ₈, hB, ?_⟩
  intro t₀ x₀ R hR u f M T F hM hT hF I D N huLocal huTail hf z hz ρ J U
  have hρ : 0 < ρ := mul_pos hθ hR
  have hρR : ρ ≤ R := mul_le_of_le_one_left hR.le (hθ₈.trans (by norm_num))
  have hRpow : 0 < R ^ p := Real.rpow_pos_of_pos hR _
  have hρpow : 0 < ρ ^ p := Real.rpow_pos_of_pos hρ _
  have hρsmall : ρ ^ p ≤ (1 / 4) * R ^ p := by
    change (θ * R) ^ p ≤ _
    rw [Real.mul_rpow hθ.le hR.le]
    exact mul_le_mul_of_nonneg_right hθp hRpow.le
  have hFitTime : J ⊆ I := by
    apply Ioo_subset_Ioo
    · have htz := hz.1.1
      change t₀ - (1 / 2) * R ^ p < z.1 at htz
      change t₀ - R ^ p ≤ z.1 - ρ ^ p
      linarith only [htz, hρsmall, hRpow]
    · exact hz.1.2
  have hCenter : ‖z.2 - x₀‖ ≤ R / 2 :=
    (by simpa only [mem_ball, dist_eq_norm] using hz.2 : ‖z.2 - x₀‖ < R / 2).le
  have hFitSpace : U ⊆ D := by
    intro y hy
    have hy' := mem_ball.mp hy
    have hCenterDist : dist z.2 x₀ ≤ R / 2 := by simpa only [dist_eq_norm] using hCenter
    have hp' : ρ ≤ R / 8 := by
      change θ * R ≤ R / 8
      have h := mul_le_mul_of_nonneg_right hθ₈ hR.le
      linarith only [h]
    exact mem_ball.mpr ((dist_triangle y z.2 x₀).trans_lt
      (by linarith only [hy', hCenterDist, hp', hR]))
  have hMle : M ≤ N := by
    change M ≤ B * (M + T + R ^ p * F)
    calc
      M = 1 * M := (one_mul _).symm
      _ ≤ B * M := mul_le_mul_of_nonneg_right hBOne hM
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity) |>.trans
        (le_add_of_nonneg_right (by positivity))) hB.le
  refine ⟨hFitTime, hFitSpace, ?_, ?_, ?_⟩
  · exact (ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hFitTime hFitSpace) huLocal).mono
      (fun _ h => h.trans hMle)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hFitTime huTail,
      ae_restrict_of_ae_restrict_of_subset hFitTime (ae_slices_of_ae_spacetime_restrict huLocal)]
      with t ht hLoc
    have hBall := ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by linarith only [hR])) hLoc
    have hmass : (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|) ≤
        ENNReal.ofReal M * (volume : Measure (Space d)) (ball x₀ R) := by
      calc
        _ ≤ ∫⁻ _ in ball x₀ R, ENNReal.ofReal M :=
          lintegral_mono_ae (hBall.mono fun y hy => ENNReal.ofReal_le_ofReal hy)
        _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
    have hMassScale :
        ENNReal.ofReal (ρ ^ (-(d : ℝ))) *
          (ENNReal.ofReal M * (volume : Measure (Space d)) (ball x₀ R)) =
        ENNReal.ofReal (A₁ * M) := by
      have hVfinite : (volume : Measure (Space d)) (ball 0 1) < ⊤ := measure_ball_lt_top
      have hV : (volume : Measure (Space d)) (ball 0 1) = ENNReal.ofReal V :=
        (ENNReal.ofReal_toReal hVfinite.ne).symm
      rw [ball_volume_eq_radius_pow hd x₀ hR, hV]
      rw [← ENNReal.ofReal_mul (pow_nonneg hR.le _), ← ENNReal.ofReal_mul hM,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
      congr 1
      change (θ * R) ^ (-(d : ℝ)) * (M * (R ^ d * V)) = θ ^ (-(d : ℝ)) * V * M
      rw [Real.mul_rpow hθ.le hR.le, ← Real.rpow_natCast R d]
      have hCancel : R ^ (-(d : ℝ)) * R ^ (d : ℝ) = 1 := by
        rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
      calc
        _ = θ ^ (-(d : ℝ)) * V * M * (R ^ (-(d : ℝ)) * R ^ (d : ℝ)) := by ring
        _ = _ := by rw [hCancel, mul_one]
    have hTailCoeff : ρ ^ (2 * s) * (((R - R / 2) / R) ^ (-((d : ℝ) + 2 * s))) *
        R ^ (-2 * s) = A₂ := by
      change (θ * R) ^ p * (((R - R / 2) / R) ^ (-((d : ℝ) + p))) * R ^ (-2 * s) = _
      rw [Real.mul_rpow hθ.le hR.le, show (R - R / 2) / R = 1 / 2 by
        field_simp [hR.ne']
        norm_num]
      have hCancel : R ^ p * R ^ (-2 * s) = 1 := by
        rw [← Real.rpow_add hR]
        simp [p]
      calc
        _ = A₂ * (R ^ p * R ^ (-2 * s)) := by dsimp only [A₂]; ring
        _ = _ := by rw [hCancel, mul_one]
    calc
      _ ≤ _ := tail_le_buffered_center_split_add_ball_mass (d := d)
        s ρ R (R / 2) R hs hρ hR (by positivity) hR (by linarith only [hR]) le_rfl
        x₀ z.2 hCenter u t
      _ ≤ ENNReal.ofReal (A₁ * M) + ENNReal.ofReal A₂ * ENNReal.ofReal T := by
        rw [hTailCoeff, ← hMassScale]
        exact add_le_add (mul_le_mul' le_rfl hmass) (mul_le_mul' le_rfl ht)
      _ ≤ ENNReal.ofReal N := by
        rw [← ENNReal.ofReal_mul hA₂, ← ENNReal.ofReal_add (mul_nonneg hA₁ hM)
          (mul_nonneg hA₂ hT)]
        apply ENNReal.ofReal_le_ofReal
        change A₁ * M + A₂ * T ≤ B * (M + T + R ^ p * F)
        calc
          _ ≤ B * M + B * T := add_le_add (mul_le_mul_of_nonneg_right hBA₁ hM)
            (mul_le_mul_of_nonneg_right hBA₂ hT)
          _ = B * (M + T) := (mul_add _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hB.le
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hFitTime hFitSpace) hf]
      with p' hp'
    refine hp'.trans ((le_div_iff₀ hρpow).mpr ?_)
    have hEB : 1 ≤ E * B := by
      rw [← mul_inv_cancel₀ hE.ne']
      exact mul_le_mul_of_nonneg_left hBE hE.le
    change F * ρ ^ p ≤ E * (B * (M + T + R ^ p * F))
    calc
      _ ≤ F * R ^ p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hρR hp.le) hF
      _ ≤ (E * B) * (R ^ p * F) := by
        rw [mul_comm F]
        exact le_mul_of_one_le_left (mul_nonneg hRpow.le hF) hEB
      _ ≤ _ := by
        rw [← mul_assoc E B (M + T + R ^ p * F)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hM hT)) (by positivity)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
