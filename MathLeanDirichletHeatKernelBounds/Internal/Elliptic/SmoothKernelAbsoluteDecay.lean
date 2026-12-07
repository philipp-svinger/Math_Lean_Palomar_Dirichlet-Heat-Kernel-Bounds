/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelReferenceTest
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CompactTestKernelFarDecay
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute-integrand decay of the actual symmetric operator applied to a
smooth compactly supported test. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal

private theorem symmetric_kernel_integrand_abs_le_majorant
    {d : ℕ} {s lower upper Q : ℝ}
    (hlower : 0 < lower) (hlowerupper : lower ≤ upper) (hupper : 0 < upper)
    (φ : Space d → ℝ) (hQ0 : 0 ≤ Q)
    (hQ : ∀ x h : Space d,
      |(2 * φ x - φ (x + h) - φ (x - h)) / min 1 (‖h‖ ^ 2)| ≤ Q)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (x h : Space d) :
    |(2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal| ≤
      (Q * upper) * cutoffEnergyRadialMajorant (d := d) s 1 h := by
  let w := cutoffEnergyRadialMajorant (d := d) s 1
  by_cases hh : h = 0
  · subst h
    have hzero : 2 * φ x - φ (x + 0) - φ (x - 0) = 0 := by simp only [add_zero, sub_zero]; ring
    change |(2 * φ x - φ (x + 0) - φ (x - 0)) * (K0 0 0).toReal| ≤
      (Q * upper) * w 0
    rw [hzero]
    simp only [zero_mul, abs_zero]
    change 0 ≤ (Q * upper) * cutoffEnergyRadialMajorant (d := d) s 1 0
    exact mul_nonneg (mul_nonneg hQ0 hupper.le)
      (cutoffEnergyRadialMajorant_nonneg s 1 0)
  · have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hmin : 0 < min 1 (‖h‖ ^ 2) :=
      lt_min_iff.mpr ⟨zero_lt_one, pow_pos hnorm 2⟩
    have hpower : 0 < ‖h‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos hnorm _
    have hquot :
        |(2 * φ x - φ (x + h) - φ (x - h)) / min 1 (‖h‖ ^ 2)| ≤ Q :=
      hQ x h
    have hsecond :
        |2 * φ x - φ (x + h) - φ (x - h)| ≤ Q * min 1 (‖h‖ ^ 2) := by
      rw [abs_div, abs_of_pos hmin] at hquot
      exact (div_le_iff₀ hmin).mp hquot
    have hdensity := normalizedKernelDensity_bounds_of_ne_zero
      K0 hK hlower hlowerupper hh
    have hkernel : (K0 0 h).toReal ≤
        upper / ‖h‖ ^ ((d : ℝ) + 2 * s) :=
      (le_div_iff₀ hpower).2 hdensity.2
    calc
      |(2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal| =
          |2 * φ x - φ (x + h) - φ (x - h)| * (K0 0 h).toReal := by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ (Q * min 1 (‖h‖ ^ 2)) * (K0 0 h).toReal :=
        mul_le_mul_of_nonneg_right hsecond ENNReal.toReal_nonneg
      _ ≤ (Q * min 1 (‖h‖ ^ 2)) *
          (upper / ‖h‖ ^ ((d : ℝ) + 2 * s)) :=
        mul_le_mul_of_nonneg_left hkernel (mul_nonneg hQ0 hmin.le)
      _ = (Q * upper) *
          (min 1 (‖h‖ ^ 2) / ‖h‖ ^ ((d : ℝ) + 2 * s)) := by ring
      _ = (Q * upper) * w h := by
        dsimp [w]
        rw [cutoffEnergyRadialMajorant_eq_truncated_rpow_density s h hh]

/-- A smooth compactly supported test has an absolutely integrable actual
symmetric-kernel integrand, with a uniform decay bound for its absolute
integral. The constant is chosen before the ellipticity lower bound, kernel,
and base point. -/
theorem smooth_compact_kernel_operator_abs_integral_decay
    {d : ℕ} (hd : 0 < d) {s upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hupper : 0 < upper) (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lower : ℝ), 0 < lower → lower ≤ upper →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        ∀ x : Space d,
          Integrable (fun h : Space d =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal) volume ∧
          ∫ h : Space d, |(2 * φ x - φ (x + h) - φ (x - h)) *
              (K0 0 h).toReal| ∂volume ≤
            C / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by
  obtain ⟨Q, hQ0, hQ⟩ :=
    smooth_compact_symmetric_second_difference_quotient_bound φ hφ hcompact
  obtain ⟨Rsupport, hRsupport, hRsupport_subset⟩ :=
    hcompact.isBounded.subset_ball_lt 1 (0 : Space d)
  have hφ_support_norm : ∀ y : Space d, φ y ≠ 0 → ‖y‖ < Rsupport := by
    intro y hy
    have hy_support : y ∈ Function.support φ := hy
    have hy_ball := hRsupport_subset (subset_tsupport φ hy_support)
    simpa only [mem_ball, dist_zero_right] using hy_ball
  let ψ : Space d → ℝ := fun y => |φ y|
  have hψcontinuous : Continuous ψ := by
    dsimp [ψ]
    exact continuous_abs.comp hφ.continuous
  have hψcompact : HasCompactSupport ψ := by
    exact hcompact.abs
  obtain ⟨Rfar, hRfar, F, hF0, hfar⟩ :=
    compactTest_kernel_far_decay hd hs0 hupper ψ hψcontinuous hψcompact
  let R : ℝ := max Rsupport Rfar
  have hRsupport_le : Rsupport ≤ R := le_max_left _ _
  have hRfar_le : Rfar ≤ R := le_max_right _ _
  have hR : 1 ≤ R := le_trans hRfar hRfar_le
  let p : ℝ := (d : ℝ) + 2 * s
  have hp0 : 0 ≤ p := by
    dsimp [p]
    positivity
  let w : Space d → ℝ := cutoffEnergyRadialMajorant (d := d) s 1
  have hw : Integrable w volume := by
    dsimp [w]
    exact integrable_cutoffEnergyRadialMajorant hd hs0 hs1 zero_lt_one
  have hw_nonneg : ∀ h : Space d, 0 ≤ w h := by
    intro h
    exact cutoffEnergyRadialMajorant_nonneg s 1 h
  have hw_integral_nonneg : 0 ≤ ∫ h : Space d, w h :=
    integral_nonneg hw_nonneg
  let B : ℝ := (Q * upper) * (∫ h : Space d, w h)
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg hQ0 hupper.le) hw_integral_nonneg
  let C : ℝ := F + B * (1 + 2 * R) ^ p
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC0, ?_⟩
  intro lower hlower hlowerupper K0 hK x
  have hKslice : Measurable (fun h : Space d => K0 0 h) := by
    have hmap : Measurable (fun h : Space d => ((0 : ℝ), (0 : Space d), h)) := by
      fun_prop
    have hcomp := hK.1.comp hmap
    change Measurable (fun h : Space d => K0 0 h) at hcomp
    exact hcomp
  have hdelta_continuous : Continuous (fun h : Space d =>
      2 * φ x - φ (x + h) - φ (x - h)) := by
    fun_prop
  let f : Space d → ℝ := fun h =>
    (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal
  have hfmeas : AEStronglyMeasurable f volume := by
    change AEStronglyMeasurable
      (fun h : Space d =>
        (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal) volume
    exact (hdelta_continuous.measurable.mul hKslice.ennreal_toReal).aestronglyMeasurable
  have hmajor : Integrable (fun h : Space d => (Q * upper) * w h) volume :=
    hw.const_mul (Q * upper)
  have hpointwise :=
    symmetric_kernel_integrand_abs_le_majorant hlower hlowerupper hupper φ hQ0 hQ K0 hK x
  have hpointwise_ae : ∀ᵐ h : Space d,
      ‖f h‖ ≤ (Q * upper) * w h := by
    filter_upwards [] with h
    rw [Real.norm_eq_abs]
    exact hpointwise h
  have hfint : Integrable f volume := hmajor.mono' hfmeas hpointwise_ae
  have habsfint : Integrable (fun h : Space d => |f h|) volume := hfint.abs
  have hnear : ∫ h : Space d, |f h| ≤ B := by
    calc
      ∫ h : Space d, |f h| ≤ ∫ h : Space d, (Q * upper) * w h :=
        integral_mono habsfint hmajor (fun h => hpointwise h)
      _ = B := by
        dsimp [B]
        rw [integral_const_mul]
  refine ⟨?_, ?_⟩
  · simpa only [f] using hfint
  · change (∫ h : Space d, |f h|) ≤
      C / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)
    by_cases hx : 2 * R ≤ ‖x‖
    · have hφx : φ x = 0 := by
        by_contra hφx
        have hsupp := hφ_support_norm x hφx
        have hfar_support : 2 * Rsupport ≤ ‖x‖ := by
          nlinarith [hx, hRsupport_le]
        linarith
      have hψx : ψ x = 0 := by
        dsimp [ψ]
        rw [hφx]
        simp
      have hxfar : 2 * Rfar ≤ ‖x‖ := by
        nlinarith [hx, hRfar_le]
      have hfarx := hfar lower K0 hK x hxfar
      let fψ : Space d → ℝ := fun h =>
        (2 * ψ x - ψ (x + h) - ψ (x - h)) * (K0 0 h).toReal
      let fsum : Space d → ℝ := fun h =>
        (|φ (x + h)| + |φ (x - h)|) * (K0 0 h).toReal
      have hnegative : ∀ h : Space d, fψ h = -fsum h := by
        intro h
        dsimp [fψ, fsum]
        rw [hψx]
        dsimp [ψ]
        ring
      have hsum_nonneg : ∀ h : Space d, 0 ≤ fsum h := by
        intro h
        dsimp [fsum]
        exact mul_nonneg
          (add_nonneg (abs_nonneg _) (abs_nonneg _)) ENNReal.toReal_nonneg
      have habsnegative : ∀ h : Space d, |fψ h| = fsum h := by
        intro h
        rw [hnegative h, abs_neg, abs_of_nonneg (hsum_nonneg h)]
      have hsumint : Integrable fsum volume := by
        apply hfarx.1.abs.congr
        exact Filter.Eventually.of_forall habsnegative
      have hnegative_integral :
          (∫ h : Space d, fψ h) = -(∫ h : Space d, fsum h) := by
        calc
          (∫ h : Space d, fψ h) = ∫ h : Space d, -fsum h :=
            integral_congr_ae (Filter.Eventually.of_forall hnegative)
          _ = -(∫ h : Space d, fsum h) := integral_neg fsum
      have hsum_integral_nonneg : 0 ≤ ∫ h : Space d, fsum h :=
        integral_nonneg hsum_nonneg
      have hsum_integral_eq :
          (∫ h : Space d, fsum h) = |∫ h : Space d, fψ h| := by
        rw [hnegative_integral, abs_neg, abs_of_nonneg hsum_integral_nonneg]
      have htarget_le_sum : ∀ h : Space d, |f h| ≤ fsum h := by
        intro h
        have hdelta_abs :
            |2 * φ x - φ (x + h) - φ (x - h)| ≤
              |φ (x + h)| + |φ (x - h)| := by
          rw [hφx]
          simpa only [mul_zero, zero_sub, abs_neg] using
            (abs_sub (-(φ (x + h))) (φ (x - h)))
        dsimp [f, fsum]
        calc
          |(2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal| =
              |2 * φ x - φ (x + h) - φ (x - h)| * (K0 0 h).toReal := by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ (|φ (x + h)| + |φ (x - h)|) * (K0 0 h).toReal :=
            mul_le_mul_of_nonneg_right hdelta_abs ENNReal.toReal_nonneg
      calc
        (∫ h : Space d, |f h|) ≤ ∫ h : Space d, fsum h :=
          integral_mono_ae habsfint hsumint
            (Filter.Eventually.of_forall htarget_le_sum)
        _ = |∫ h : Space d, fψ h| := hsum_integral_eq
        _ ≤ F / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := hfarx.2
        _ ≤ C / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          dsimp [C]
          exact le_add_of_nonneg_right (mul_nonneg hB0 (Real.rpow_nonneg (by linarith) _))
    · have hbase : 1 + ‖x‖ ≤ 1 + 2 * R := by
        have hx' : ‖x‖ < 2 * R := lt_of_not_ge hx
        linarith
      have hpower : (1 + ‖x‖) ^ p ≤ (1 + 2 * R) ^ p :=
        Real.rpow_le_rpow (by positivity) hbase hp0
      have hden : 0 < (1 + ‖x‖) ^ p :=
        Real.rpow_pos_of_pos (by positivity) _
      apply (le_div_iff₀ hden).mpr
      calc
        (∫ h : Space d, |f h|) * (1 + ‖x‖) ^ p ≤
            B * (1 + ‖x‖) ^ p :=
          mul_le_mul_of_nonneg_right hnear hden.le
        _ ≤ B * (1 + 2 * R) ^ p :=
          mul_le_mul_of_nonneg_left hpower hB0
        _ ≤ F + B * (1 + 2 * R) ^ p :=
          le_add_of_nonneg_left hF0

end MathLeanDirichletHeatKernelBounds.Internal
