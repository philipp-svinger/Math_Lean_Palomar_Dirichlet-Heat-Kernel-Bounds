/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Order and positivity for the actual ordinary tails in the Hopf argument. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Joint a.e. strong measurability on the time window supplies an a.e.
strongly measurable ordinary tail there. -/
theorem aeStronglyMeasurable_ordinary_tail_on_window
    {d : ℕ} (s R : ℝ) (x₀ : Space d) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ))) :
    AEStronglyMeasurable (fun t => tail s R x₀ u t) (volume.restrict I) := by
  let g := hu.mk u
  have hEq : (fun t => tail s R x₀ u t) =ᵐ[volume.restrict I] fun t => tail s R x₀ g t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk] with t ht
    change (fun x => u (t, x)) =ᵐ[volume.restrict (univ : Set (Space d))]
      (fun x => g (t, x)) at ht
    rw [Measure.restrict_univ] at ht
    exact tail_congr_ae s R x₀ t ht
  exact (measurable_tail_time s R x₀ hu.measurable_mk).aestronglyMeasurable.congr hEq.symm

/-- Almost-everywhere order between nonnegative fields passes to the actual
ordinary tail time norm, including the infinite time exponent. -/
theorem ordinary_tail_time_norm_mono_of_ae_nonneg
    {d : ℕ} (p : ℝ≥0∞) (s R : ℝ) (x₀ : Space d) (I : Set ℝ)
    (u v : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hOrder : ∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ u z ∧ u z ≤ v z) :
    tailTimeNorm p I s R x₀ u ≤ tailTimeNorm p I s R x₀ v := by
  unfold tailTimeNorm
  apply eLpNorm_mono_eNorm_ae (aeStronglyMeasurable_ordinary_tail_on_window s R x₀ I u hu)
  simp only [eNorm_eq_self]
  filter_upwards [ae_slices_of_ae_spacetime_restrict hOrder] with t ht
  unfold tail
  refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
  have ht' : ∀ᵐ x : Space d ∂volume, 0 ≤ u (t, x) ∧ u (t, x) ≤ v (t, x) := by
    simpa only [Measure.restrict_univ] using ht
  filter_upwards [ae_mono Measure.restrict_le_self ht'] with y hy
  rw [abs_of_nonneg hy.1, abs_of_nonneg (hy.1.trans hy.2)]
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hy.2 (Real.rpow_nonneg (norm_nonneg _) _))

/-- A positive height on a separated ball for a positive-measure part of a
past time interval gives a strictly positive actual ordinary time-L¹ tail. -/
theorem ordinary_tail_time_one_pos_of_ae_lower_on_ball
    {d : ℕ} {s R a c : ℝ} (hs : 0 < s) (hR : 0 < R) (ha : 0 < a) (hc : 0 < c)
    (x₀ y₀ : Space d) {I J : Set ℝ} (hJI : J ⊆ I)
    (hJ : 0 < (volume : Measure ℝ) J)
    (hSep : ball y₀ a ⊆ (ball x₀ R)ᶜ)
    (u : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hHeight : ∀ᵐ z ∂volume.restrict (J ×ˢ ball y₀ a), c ≤ u z) :
    0 < tailTimeNorm 1 I s R x₀ u := by
  let b := dist y₀ x₀ + a
  have hb : 0 < b := add_pos_of_nonneg_of_pos dist_nonneg ha
  let k := c / b ^ ((d : ℝ) + 2 * s)
  have hk : 0 < k := div_pos hc (Real.rpow_pos_of_pos hb _)
  let L := ENNReal.ofReal (R ^ (2 * s)) * (ENNReal.ofReal k * volume (ball y₀ a))
  have hL : 0 < L := by
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hk).ne' (measure_ball_pos volume y₀ ha).ne').ne'
  have hTail : ∀ᵐ t ∂volume.restrict J, L ≤ tail s R x₀ u t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hHeight] with t ht
    unfold tail
    refine mul_le_mul' le_rfl ?_
    calc
      ENNReal.ofReal k * volume (ball y₀ a) =
          ∫⁻ _ in ball y₀ a, ENNReal.ofReal k := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in ball y₀ a, ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
        apply lintegral_mono_ae
        filter_upwards [ht, ae_restrict_mem measurableSet_ball] with y hy hyB
        have hyD : R ≤ dist y x₀ := le_of_not_gt (hSep hyB)
        have hNorm : ‖y - x₀‖ ≤ b := by
          rw [← dist_eq_norm]
          exact (dist_triangle y y₀ x₀).trans (by
            dsimp only [b]
            rw [add_comm]
            exact add_le_add_right (mem_ball.mp hyB).le _)
        have hPos : 0 < ‖y - x₀‖ := by rw [← dist_eq_norm]; exact hR.trans_le hyD
        have hP : 0 < ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hPos _
        have hPower := Real.rpow_le_rpow hPos.le hNorm (by positivity : 0 ≤ (d : ℝ) + 2 * s)
        apply ENNReal.ofReal_le_ofReal
        exact (div_le_div_of_nonneg_left hc.le hP hPower).trans
          (div_le_div_of_nonneg_right (hy.trans (le_abs_self _)) hP.le)
      _ ≤ _ := lintegral_mono_set hSep
  unfold tailTimeNorm
  rw [eLpNorm_one_eq_lintegral_eNorm (aeStronglyMeasurable_ordinary_tail_on_window s R x₀ I u hu)]
  simp only [eNorm_eq_self]
  have h : L * (volume : Measure ℝ) J ≤ ∫⁻ t in J, tail s R x₀ u t := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    exact lintegral_mono_ae hTail
  exact (ENNReal.mul_pos hL.ne' hJ.ne').trans_le (h.trans (lintegral_mono_set hJI))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
