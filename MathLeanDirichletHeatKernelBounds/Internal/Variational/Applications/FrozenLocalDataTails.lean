/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailTimeL1Split
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedTailBounds

/-! Tail changes at the three radii in the L¹-data frozen replacement estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric Filter
open scoped ENNReal

/-- The modified tail is the ordinary tail of the spatially cut-off data at
order (s-σ/2), with the same normalization. -/
theorem modifiedTail_eq_cutoff_ordinaryTail
    {d : ℕ} (s σ : ℝ) (B : Set (Space d)) (hB : MeasurableSet B)
    (R : ℝ) (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTail s σ B R x₀ u t =
      tail (s - σ / 2) R x₀ (fun z => B.indicator (fun y => u (z.1, y)) z.2) t := by
  classical
  unfold modifiedTail tail
  rw [show 2 * (s - σ / 2) = 2 * s - σ by ring]
  congr 1
  let G : Space d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))
  have hSet : (ball x₀ R)ᶜ ∩ B = B \ ball x₀ R := by
    ext y
    simp [and_comm]
  have hi := lintegral_indicator (μ := (volume : Measure (Space d)).restrict (ball x₀ R)ᶜ) hB G
  rw [Measure.restrict_restrict hB, inter_comm B, hSet] at hi
  refine hi.symm.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (measurableSet_ball.compl : MeasurableSet (ball x₀ R)ᶜ)]
    with y _
  by_cases hyB : y ∈ B
  · rw [indicator_of_mem hyB, indicator_of_mem hyB]
    dsimp only [G]
    rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]
    rw [show -((d : ℝ) + (2 * s - σ)) = -(d : ℝ) - 2 * s + σ by ring]
  · rw [indicator_of_notMem hyB, indicator_of_notMem hyB]
    simp

/-- The part of the ordinary tail outside the original unit ball is bounded
by the original tail at the origin. The local contribution uses the actual
modified tail at the new center and radius. -/
theorem tail_le_modifiedTail_add_origin_tail
    {d : ℕ} {s σ : ℝ} (hs : 0 < s) (hσ : 0 ≤ σ)
    (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    {R : ℝ} (hR : 0 < R) (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s R x₀ u t ≤ modifiedTail s σ (ball 0 1) R x₀ u t +
      ENNReal.ofReal (R ^ (2 * s) * (2 : ℝ) ^ ((d : ℝ) + 2 * s)) * tail s 1 0 u t := by
  let B : Set (Space d) := ball 0 1
  let S : Set (Space d) := (ball x₀ R)ᶜ \ B
  let p : ℝ := (d : ℝ) + 2 * s
  let C : ℝ := (2 : ℝ) ^ p
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : MeasurableSet S := measurableSet_ball.compl.diff measurableSet_ball
  have hcenter : ‖x₀‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hx₀
  have hfar : (∫⁻ y in S, ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ p)) ≤
      ENNReal.ofReal C * tail s 1 0 u t := by
    calc
      _ ≤ ∫⁻ y in S, ENNReal.ofReal C * ENNReal.ofReal (|u (t, y)| / ‖y‖ ^ p) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with y hy
        have hy1 : 1 ≤ ‖y‖ := by
          simpa only [B, mem_ball, dist_zero_right, not_lt] using hy.2
        have hycompare : ‖y‖ / 2 ≤ ‖y - x₀‖ := by
          have h := norm_add_le (y - x₀) x₀
          rw [sub_add_cancel] at h
          linarith
        have hN : 0 < ‖y - x₀‖ := lt_of_lt_of_le (by linarith) hycompare
        have hyPow : ‖y‖ ^ p ≤ C * ‖y - x₀‖ ^ p := by
          dsimp only [C]
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by dsimp [p]; positivity)
        rw [← ENNReal.ofReal_mul hC]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hN _)
          (Real.rpow_pos_of_pos (by linarith : 0 < ‖y‖) _)]
        have h := mul_le_mul_of_nonneg_left hyPow (abs_nonneg (u (t, y)))
        exact h.trans_eq (by ring)
      _ = ENNReal.ofReal C * (∫⁻ y in S, ENNReal.ofReal (|u (t, y)| / ‖y‖ ^ p)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
        unfold tail
        simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left (lintegral_mono_set (fun _ hy => hy.2)) bot_le
  have h := tail_le_modifiedTail_add_exterior s σ hσ B measurableSet_ball R hR x₀ u t
  refine h.trans (add_le_add le_rfl ?_)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hfar bot_le

/-- The tail at a smaller radius is bounded by the larger-radius tail
and a local essential height, using only the ball-volume coefficient. -/
theorem tail_le_parent_tail_add_local_height
    {d : ℕ} (hd : 0 < d) {s r R : ℝ} (hs : 0 < s)
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (x₀ : Space d)
    (u : SpaceTime d → ℝ) (t A : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x₀ R), |u (t, y)| ≤ A) :
    tail s r x₀ u t ≤ tail s R x₀ u t +
      ENNReal.ofReal ((R / r) ^ d * (volume : Measure (Space d)).real (ball 0 1) * A) := by
  have he := tail_le_radius_split_add_ball_mass s r R hs hr hR hrR x₀ u t
  refine he.trans (add_le_add ?_ ?_)
  · have hcoef : ENNReal.ofReal ((r / R) ^ (2 * s)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one
        (div_nonneg hr.le hR.le) ((div_le_one hR).2 hrR) (by positivity))
    exact (mul_le_mul_of_nonneg_right hcoef bot_le).trans_eq (one_mul _)
  · have hlocal : (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|) ≤
        ENNReal.ofReal A * volume (ball x₀ R) := by
      refine (lintegral_mono_ae (hbound.mono fun _ hy => ENNReal.ofReal_le_ofReal hy)).trans_eq ?_
      rw [lintegral_const, Measure.restrict_apply_univ]
    refine (mul_le_mul_of_nonneg_left hlocal bot_le).trans_eq ?_
    let V := (volume : Measure (Space d)).real (ball 0 1)
    rw [ball_volume_eq_radius_pow hd x₀ hR,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure (Space d)))
        (x := 0) (r := 1)).ne]
    change ENNReal.ofReal (r ^ (-(d : ℝ))) *
        (ENNReal.ofReal A * (ENNReal.ofReal (R ^ d) * ENNReal.ofReal V)) = _
    rw [← ENNReal.ofReal_mul (pow_nonneg hR.le _), ← ENNReal.ofReal_mul hA,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    congr 1
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, div_pow]
    ring

/-- The moving-mean modified tail at (r) is controlled by the actual tail
at (R) and the essential height on the actual larger ball. -/
theorem modifiedTail_moving_ball_mean_le_parent_tail_add_height
    {d : ℕ} (hd : 0 < d) {s σ r R : ℝ} (hsσ : σ < 2 * s)
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (x₀ : Space d)
    (B : Set (Space d)) (hB : MeasurableSet B)
    (u : SpaceTime d → ℝ) (t A : ℝ) (hA : 0 ≤ A)
    (hu : AEMeasurable (fun y => u (t, y)) volume)
    (hbound : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x₀ R), |u (t, y)| ≤ A) :
    modifiedTail s σ B r x₀
      (fun z => u z - (⨍ y in ball x₀ r, u (z.1, y) ∂volume)) t ≤
    modifiedTail s σ B R x₀ u t +
      ENNReal.ofReal (((R / r) ^ d * (volume : Measure (Space d)).real (ball 0 1) +
        (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * (s - σ / 2))) * A) := by
  classical
  let c : ℝ → ℝ := fun τ => ⨍ y in ball x₀ r, u (τ, y) ∂volume
  have hc : |c t| ≤ A := by
    let μ : Measure (Space d) := volume.restrict (ball x₀ r)
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hv : 0 < μ.real univ := by
      dsimp only [μ]
      rw [measureReal_restrict_apply_univ, ball_volume_real_eq_radius_pow hd x₀ hr]
      exact mul_pos (pow_pos hr _) (unit_ball_volume_real_pos hd)
    have hsmall : ∀ᵐ y ∂μ, ‖u (t, y)‖ ≤ A := by
      simpa only [Real.norm_eq_abs] using
        ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) hbound
    have hh := norm_integral_le_of_norm_le_const hsmall
    change |⨍ y, u (t, y) ∂μ| ≤ A
    rw [average_eq, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le)]
    rw [← div_eq_inv_mul, div_le_iff₀ hv]
    simpa only [Real.norm_eq_abs] using hh
  have hCut : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x₀ R),
      |B.indicator (fun y => u (t, y)) y| ≤ A := by
    filter_upwards [hbound] with y hy
    by_cases hyB : y ∈ B
    · simpa only [indicator_of_mem hyB] using hy
    · simpa only [indicator_of_notMem hyB, abs_zero] using hA
  have hs' : 0 < s - σ / 2 := by linarith
  have hsplit := tail_le_parent_tail_add_local_height hd hs' hr hR hrR x₀
    (fun z => B.indicator (fun y => u (z.1, y)) z.2) t A hA hCut
  rw [← modifiedTail_eq_cutoff_ordinaryTail s σ B hB r,
    ← modifiedTail_eq_cutoff_ordinaryTail s σ B hB R] at hsplit
  have hcTail : modifiedTail s σ B r x₀ (fun z => -c z.1) t ≤
      ENNReal.ofReal (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) /
        (2 * (s - σ / 2))) * A) := by
    rw [modifiedTail_eq_cutoff_ordinaryTail s σ B hB r]
    refine le_trans ?_ (Interior.ordinaryTail_constant_eq hd hs' hr x₀ A hA t).le
    unfold tail
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply lintegral_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hyB : y ∈ B
    · simpa only [indicator_of_mem hyB, abs_neg, abs_of_nonneg hA] using hc
    · simpa only [indicator_of_notMem hyB, abs_zero, abs_of_nonneg hA] using hA
  have hsummand := modifiedTail_add_le_ae s σ B r x₀
    (u := u) (v := fun z => -c z.1) t hu
    (show AEMeasurable (fun _ : Space d => -c t) volume from aemeasurable_const)
  have heq : (fun z => u z - c z.1) = (fun z => u z + (-c z.1)) := by
    funext z
    exact sub_eq_add_neg _ _
  rw [heq]
  refine hsummand.trans ((add_le_add hsplit hcTail).trans_eq ?_)
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring_nf

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
