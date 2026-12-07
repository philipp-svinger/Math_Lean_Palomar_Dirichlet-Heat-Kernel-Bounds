/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakTestScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Parabolic normalization of short-jump positive-level masses. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Set Metric MeasureTheory Filter
open scoped ENNReal

/-- A fixed parabolic affine map pulls every concentric physical cylinder
back to the corresponding normalized cylinder. -/
theorem shortJump_local_cylinder_preimage {d : ℕ} (b : ℝ) (x₀ : Space d)
    (L s : ℝ) (hL : 0 < L) (O : Space d ≃ₗᵢ[ℝ] Space d) (r : ℝ) (hr : 0 ≤ r) :
    spacetimeAffine b x₀ L s hL O ⁻¹'
        (Ioo (b - (L * r) ^ (2 * s)) b ×ˢ ball x₀ (L * r)) =
      Ioo (-r ^ (2 * s)) 0 ×ˢ ball (0 : Space d) r := by
  let P := spacetimeAffine b x₀ L s hL O
  have ht : timeAffine b L s hL '' Ioo (-r ^ (2 * s)) 0 =
      Ioo (b - (L * r) ^ (2 * s)) b := by
    rw [timeAffine_image_Ioo]
    simp only [timeAffine_apply, mul_zero, add_zero, Real.mul_rpow hL.le hr, mul_neg,
      sub_eq_add_neg]
  have hx : spatialAffine x₀ L hL O '' ball 0 r = ball x₀ (L * r) := by
    rw [spatialAffine_image_ball]
    simp only [spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hProduct : P '' (Ioo (-r ^ (2 * s)) 0 ×ˢ ball (0 : Space d) r) =
      (timeAffine b L s hL '' Ioo (-r ^ (2 * s)) 0) ×ˢ
        (spatialAffine x₀ L hL O '' ball 0 r) := Set.prod_image_image_eq.symm
  rw [ht, hx] at hProduct
  change P ⁻¹' _ = _
  rw [← hProduct, Set.preimage_image_eq _ P.injective]

/-- Exact Jacobian for a scalar function of a locally AE measurable section. -/
theorem shortJump_normalized_integral_eq {d : ℕ} (b : ℝ) (x₀ : Space d)
    (L s : ℝ) (hL : 0 < L) (O : Space d ≃ₗᵢ[ℝ] Space d) (r : ℝ) (hr : 0 ≤ r)
    (u : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u
      (volume.restrict (Ioo (b - (L * r) ^ (2 * s)) b ×ˢ ball x₀ (L * r))))
    (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ z in Ioo (-r ^ (2 * s)) 0 ×ˢ ball (0 : Space d) r,
        F (u (spacetimeAffine b x₀ L s hL O z))) =
      (L ^ ((d : ℝ) + 2 * s))⁻¹ *
        ∫ z in Ioo (b - (L * r) ^ (2 * s)) b ×ˢ ball x₀ (L * r),
          F (u z) := by
  let A := Ioo (b - (L * r) ^ (2 * s)) b ×ˢ ball x₀ (L * r)
  let P := spacetimeAffine b x₀ L s hL O
  let v := hu.mk u
  let φ : SpaceTime d → ℝ := fun z => F (u z)
  let ψ : SpaceTime d → ℝ := fun z => F (v z)
  have hψ : Measurable ψ := hF.comp hu.measurable_mk
  have hφψ : φ =ᵐ[volume.restrict A] ψ := by
    filter_upwards [hu.ae_eq_mk] with z hz
    exact congrArg F hz
  have hpull :
      ∀ᵐ z ∂volume.restrict (P ⁻¹' A), φ (P z) = ψ (P z) :=
    spacetimeAffine_ae_pull b x₀ L s hL O A hφψ
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_ball
  have hPreimage := shortJump_local_cylinder_preimage b x₀ L s hL O r hr
  rw [← hPreimage]
  calc
    (∫ z in P ⁻¹' A, φ (P z)) = ∫ z in P ⁻¹' A, ψ (P z) := integral_congr_ae hpull
    _ = (L ^ ((d : ℝ) + 2 * s))⁻¹ * ∫ z in A, ψ z :=
      spacetimeAffine_integral_restrict b x₀ L s hL O A hA ψ hψ
    _ = _ := congrArg (fun y : ℝ => (L ^ ((d : ℝ) + 2 * s))⁻¹ * y)
      (integral_congr_ae hφψ).symm

/-- Exact Jacobian for the positive-level mass of an actually AE measurable
function. -/
theorem shortJump_normalized_level_mass_eq {d : ℕ} (b : ℝ) (x₀ : Space d)
    (L s : ℝ) (hL : 0 < L) (O : Space d ≃ₗᵢ[ℝ] Space d) (r : ℝ) (hr : 0 ≤ r)
    (u : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u
      (volume.restrict (Ioo (b - (L * r) ^ (2 * s)) b ×ˢ ball x₀ (L * r)))) (k : ℝ) :
    (∫ z in Ioo (-r ^ (2 * s)) 0 ×ˢ ball (0 : Space d) r,
        levelPositivePart k (u (spacetimeAffine b x₀ L s hL O z)) ^ 2) =
      (L ^ ((d : ℝ) + 2 * s))⁻¹ *
        ∫ z in Ioo (b - (L * r) ^ (2 * s)) b ×ˢ ball x₀ (L * r),
          levelPositivePart k (u z) ^ 2 :=
  shortJump_normalized_integral_eq b x₀ L s hL O r hr u hu
    (fun c => levelPositivePart k c ^ 2)
      ((levelPositivePart_lipschitz k).continuous.measurable.pow_const 2)

/-- The De Giorgi gain exactly cancels the inverse time factor when both
positive-level masses are divided by the parabolic volume factor. -/
theorem shortJump_normalized_mass_step {d : ℕ} (hd : 0 < d) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) (B g Y Z : ℝ) (hY : 0 ≤ Y)
    (hStep : Z ≤ B * L ^ (-2 * s) *
      (Y / g ^ 2) ^ (2 * s / ((d : ℝ) + 2 * s)) * Y) :
    let J := (L ^ ((d : ℝ) + 2 * s))⁻¹
    J * Z ≤ B * (J * Y / g ^ 2) ^ (2 * s / ((d : ℝ) + 2 * s)) * (J * Y) := by
  let q := (d : ℝ) + 2 * s
  let δ := 2 * s / q
  let J := (L ^ q)⁻¹
  have hq : 0 < q := add_pos (Nat.cast_pos.mpr hd) (mul_pos zero_lt_two hs)
  have hJ : 0 ≤ J := inv_nonneg.mpr (Real.rpow_nonneg hL.le _)
  have hPower : J ^ δ = L ^ (-2 * s) := by
    have hexp : (-q) * δ = -2 * s := by
      dsimp only [δ]
      field_simp [hq.ne']
    dsimp only [J]
    rw [← Real.rpow_neg hL.le, ← Real.rpow_mul hL.le, hexp]
  change J * Z ≤ B * (J * Y / g ^ 2) ^ δ * (J * Y)
  calc
    _ ≤ J * (B * L ^ (-2 * s) * (Y / g ^ 2) ^ δ * Y) :=
      mul_le_mul_of_nonneg_left hStep hJ
    _ = _ := by
      rw [show J * Y / g ^ 2 = J * (Y / g ^ 2) by ring,
        Real.mul_rpow hJ (div_nonneg hY (sq_nonneg _)), hPower]
      ring

/-- The L² mass on the normalized unit cylinder is controlled by the
sectionwise L² bound on the doubled truncation ball. -/
theorem shortJump_normalized_L2_le {d : ℕ} (b : ℝ) (x₀ : Space d)
    {L ρ s : ℝ} (hL : 0 < L) (hLρ : L ≤ 2 * ρ) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (u : SpaceTime d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hu : MemLp u 2 (volume.restrict (Ioo (b - L ^ (2 * s)) b ×ˢ ball x₀ L)))
    (hSections : ∀ t, MemLp (fun x => u (t, x)) 2 volume)
    (hMass : ∀ᵐ t ∂volume.restrict (Ioo (b - L ^ (2 * s)) b),
      Real.sqrt (∫ x in ball x₀ (2 * ρ), u (t, x) ^ 2) ≤ M) :
    let v (z : SpaceTime d) := u (spacetimeAffine b x₀ L s hL O z)
    let Q := Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1
    MemLp v 2 (volume.restrict Q) ∧
      (eLpNorm v 2 (volume.restrict Q)).toReal ≤ L ^ (-(d : ℝ) / 2) * M := by
  intro v Q
  let I := Ioo (b - L ^ (2 * s)) b
  let D := ball x₀ L
  let μ : Measure (SpaceTime d) := volume.restrict Q
  have hDQ : MeasurableSet (I ×ˢ D) := measurableSet_Ioo.prod measurableSet_ball
  have hQ := shortJump_local_cylinder_preimage b x₀ L s hL O 1 (by norm_num)
  simp only [mul_one, Real.one_rpow] at hQ
  have hv : MemLp v 2 μ := by
    have hQ' : spacetimeAffine b x₀ L s hL O ⁻¹' (I ×ˢ D) = Q := hQ
    have hPull := memLp_spacetimeAffine_pull (I ×ˢ D) hDQ u hu b x₀ L s hL O
    rw [hQ'] at hPull
    exact hPull
  have hP : Integrable (fun z => u z ^ 2) ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod I D]
    exact hu.integrable_sq
  have hSectSq : ∀ᵐ t ∂volume.restrict I, (∫ x in D, u (t, x) ^ 2) ≤ M ^ 2 := by
    filter_upwards [hMass] with t ht
    have hIntegrable := (hSections t).integrable_sq.mono_measure
      (Measure.restrict_le_self (s := ball x₀ (2 * ρ)))
    have hsquare : 0 ≤ ∫ x in ball x₀ (2 * ρ), u (t, x) ^ 2 :=
      integral_nonneg fun x => sq_nonneg (u (t, x))
    calc
      _ ≤ ∫ x in ball x₀ (2 * ρ), u (t, x) ^ 2 :=
        integral_mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hLρ))
          (ae_of_all _ fun x => sq_nonneg (u (t, x))) hIntegrable
      _ = Real.sqrt (∫ x in ball x₀ (2 * ρ), u (t, x) ^ 2) ^ 2 := (Real.sq_sqrt hsquare).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
  have hInt : (∫ z in I ×ˢ D, u z ^ 2) ≤ L ^ (2 * s) * M ^ 2 := by
    rw [spacetime_restrict_eq_prod I D, integral_prod _ hP]
    have htime : 0 < L ^ (2 * s) := Real.rpow_pos_of_pos hL _
    calc
      _ ≤ ∫ t in I, (M ^ 2) :=
        integral_mono_ae hP.integral_prod_left (integrableOn_const measure_Ioo_lt_top.ne) hSectSq
      _ = _ := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo]
        simp only [smul_eq_mul]
        rw [show b - (b - L ^ (2 * s)) = L ^ (2 * s) by ring,
          ENNReal.toReal_ofReal htime.le]
  have hEq := shortJump_normalized_integral_eq b x₀ L s hL O 1 (by norm_num)
    u (by simpa only [mul_one] using hu.aestronglyMeasurable)
    (fun a : ℝ => a ^ 2) (measurable_id.pow_const 2)
  simp only [mul_one, Real.one_rpow] at hEq
  have hScale : (L ^ ((d : ℝ) + 2 * s))⁻¹ * L ^ (2 * s) = L ^ (-(d : ℝ)) := by
    rw [← Real.rpow_neg hL.le, ← Real.rpow_add hL]
    congr 1
    ring
  have hBound : (∫ z, v z ^ 2 ∂μ) ≤ (L ^ (-(d : ℝ) / 2) * M) ^ 2 := by
    have hpow : (L ^ (-(d : ℝ) / 2)) ^ (2 : ℕ) = L ^ (-(d : ℝ)) := by
      rw [← Real.rpow_mul_natCast hL.le]
      congr 1
      norm_num
    calc
      _ = (L ^ ((d : ℝ) + 2 * s))⁻¹ * ∫ z in I ×ˢ D, u z ^ 2 := hEq
      _ ≤ (L ^ ((d : ℝ) + 2 * s))⁻¹ * (L ^ (2 * s) * M ^ 2) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr (Real.rpow_nonneg hL.le _))
      _ = _ := by rw [← mul_assoc, hScale, mul_pow, hpow]
  refine ⟨hv, ?_⟩
  have hNorm : eLpNorm v 2 μ = ENNReal.ofReal (Real.sqrt (∫ z, v z ^ 2 ∂μ)) := by
    simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using
      hv.eLpNorm_eq_integral_rpow_norm
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  change (eLpNorm v 2 μ).toReal ≤ _
  rw [hNorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt hBound).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hL.le _) hM))

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
