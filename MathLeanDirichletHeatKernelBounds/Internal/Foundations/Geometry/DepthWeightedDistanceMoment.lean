/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundedPatchDistanceMoment

/-! The inverse-distance moment with the correct center-depth factor. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DistanceIntegrals

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- On a bounded patch, the moment of order `η` costs the spatial volume
times `max(r, d_Ω(x))^(-η)`. This retains the better depth factor when the
child ball lies strictly inside the domain. -/
theorem integral_boundaryDistance_neg_rpow_le_depth_weight_exists
    {d : ℕ} (hd : 0 < d) {α η : ℝ} {Ω : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hα : α ∈ Ioo 0 1) (hΩc : Ωᶜ.Nonempty)
    (hη : η ∈ Ioo 0 1) (L A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ ball (0 : Space d) L, ∀ r : ℝ, 0 < r → r ≤ A →
        IntegrableOn (fun y => boundaryDistance Ω y ^ (-η)) (Ω ∩ ball x r) volume ∧
        (∫ y in Ω ∩ ball x r, boundaryDistance Ω y ^ (-η)) ≤
          C * r ^ (d : ℝ) * (max r (boundaryDistance Ω x)) ^ (-η) := by
  obtain ⟨B, hB, hMoment⟩ := integral_boundaryDistance_neg_rpow_on_bounded_patch_exists
    hd hΩ hα hΩc L A η hη
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let C := (2 : ℝ) ^ η * (B + V)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x hx r hr hrA
  let δ := boundaryDistance Ω x
  let ℓ := max r δ
  let U := Ω ∩ ball x r
  let μ := (volume : Measure (Space d)).restrict U
  let f (y : Space d) := boundaryDistance Ω y ^ (-η)
  obtain ⟨hInt, hBound⟩ := hMoment x hx r hr hrA
  have hℓ : 0 < ℓ := hr.trans_le (le_max_left _ _)
  have hTwo : 0 < (2 : ℝ) ^ η := Real.rpow_pos_of_pos (by norm_num) _
  have hNeg : -η ≤ 0 := neg_nonpos.mpr hη.1.le
  refine ⟨hInt, ?_⟩
  rcases le_total δ (2 * r) with hNear | hDeep
  · have hmax : ℓ ≤ 2 * r := max_le (by linarith only [hr]) hNear
    have hScale : r ^ (-η) ≤ (2 : ℝ) ^ η * ℓ ^ (-η) := by
      have hInv := Real.rpow_le_rpow_of_nonpos hℓ hmax hNeg
      have hCancel : (2 : ℝ) ^ η * (2 : ℝ) ^ (-η) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      calc
        _ = (2 : ℝ) ^ η * (2 * r) ^ (-η) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, ← mul_assoc, hCancel, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hInv hTwo.le
    calc
      _ ≤ B * r ^ ((d : ℝ) - η) := hBound
      _ = (B * r ^ (d : ℝ)) * r ^ (-η) := by rw [sub_eq_add_neg, Real.rpow_add hr, mul_assoc]
      _ ≤ (B * r ^ (d : ℝ)) * ((2 : ℝ) ^ η * ℓ ^ (-η)) :=
        mul_le_mul_of_nonneg_left hScale (by positivity)
      _ = ((2 : ℝ) ^ η * B) * r ^ (d : ℝ) * ℓ ^ (-η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV.le) hTwo.le)
        (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hℓ.le _)
  · have hδ : 0 < δ := (by positivity : 0 < 2 * r).trans_le hDeep
    have hEq : ℓ = δ := max_eq_right ((by linarith only [hr] : r ≤ 2 * r).trans hDeep)
    have hμfin : (volume : Measure (Space d)) U < ∞ :=
      (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hμfin.ne
    have hVol : μ.real univ ≤ V * r ^ (d : ℝ) := by
      rw [measureReal_restrict_apply_univ, Real.rpow_natCast, mul_comm V,
        show V = (volume : Measure (Space d)).real (ball 0 1) from rfl,
        ← ball_volume_real_eq_radius_pow hd x hr]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have hDom : ∀ᵐ y ∂μ, f y ≤ (δ / 2) ^ (-η) := by
      filter_upwards [ae_restrict_mem (hΩ.1.measurableSet.inter measurableSet_ball)] with y hy
      have hDist := boundaryDistance_le_add_dist Ω x y
      rw [dist_comm] at hDist
      have hr' := mem_ball.mp hy.2
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith only [hDist, hr', hDeep]) hNeg
    have hPow : (δ / 2) ^ (-η) = (2 : ℝ) ^ η * ℓ ^ (-η) := by
      rw [hEq, Real.div_rpow hδ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) η,
        div_inv_eq_mul, mul_comm]
    calc
      _ ≤ ∫ _y, (δ / 2) ^ (-η) ∂μ := integral_mono_ae hInt (integrable_const _) hDom
      _ = μ.real univ * ((2 : ℝ) ^ η * ℓ ^ (-η)) := by rw [integral_const, smul_eq_mul, hPow]
      _ ≤ (V * r ^ (d : ℝ)) * ((2 : ℝ) ^ η * ℓ ^ (-η)) :=
        mul_le_mul_of_nonneg_right hVol (by positivity)
      _ = ((2 : ℝ) ^ η * V) * r ^ (d : ℝ) * ℓ ^ (-η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB.le) hTwo.le)
        (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hℓ.le _)

end MathLeanDirichletHeatKernelBounds.Internal.DistanceIntegrals

end
