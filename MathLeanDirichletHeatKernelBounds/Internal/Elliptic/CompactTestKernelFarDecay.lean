/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform far-field decay for compactly supported continuous tests

The estimate uses the full second difference, without a factor of one half, and is uniform over
kernels and evaluation points.
-/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

private theorem compactTest_kernel_upper_of_ne_zero
    {d : ℕ} {s lower upper : ℝ}
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (hupper : 0 < upper) {h : Space d} (hh : h ≠ 0) :
    (K0 0 h).toReal ≤ upper / ‖h‖ ^ ((d : ℝ) + 2 * s) := by
  have hden : 0 < ‖h‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hh) _
  have hbound : K0 0 h ≤
      ENNReal.ofReal (upper / ‖h‖ ^ ((d : ℝ) + 2 * s)) := by
    simpa only [zero_sub, norm_neg] using (hK.2.2 0 0 h (Ne.symm hh)).2
  calc
    (K0 0 h).toReal ≤
        (ENNReal.ofReal (upper / ‖h‖ ^ ((d : ℝ) + 2 * s))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = upper / ‖h‖ ^ ((d : ℝ) + 2 * s) :=
      ENNReal.toReal_ofReal (div_nonneg hupper.le hden.le)

private theorem compactTest_kernel_upper_of_far_displacement
    {d : ℕ} {s lower upper : ℝ}
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (hupper : 0 < upper) (hD : 0 ≤ (d : ℝ) + 2 * s)
    (x h : Space d) (hh : 0 < ‖h‖)
    (hscale : 1 + ‖x‖ ≤ 4 * ‖h‖) :
    (K0 0 h).toReal ≤
      upper * (4 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by
  have hbase : 0 < 1 + ‖x‖ := by positivity
  have hp : (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) ≤
      (4 : ℝ) ^ ((d : ℝ) + 2 * s) * ‖h‖ ^ ((d : ℝ) + 2 * s) := by
    calc
      (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) ≤
          (4 * ‖h‖) ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_le_rpow hbase.le hscale hD
      _ = (4 : ℝ) ^ ((d : ℝ) + 2 * s) * ‖h‖ ^ ((d : ℝ) + 2 * s) :=
        Real.mul_rpow (by norm_num) (norm_nonneg h)
  refine (compactTest_kernel_upper_of_ne_zero K0 hK hupper
    (norm_pos_iff.mp hh)).trans ?_
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hh _)
    (Real.rpow_pos_of_pos hbase _)).2
  calc
    upper * (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) ≤
        upper * ((4 : ℝ) ^ ((d : ℝ) + 2 * s) *
          ‖h‖ ^ ((d : ℝ) + 2 * s)) :=
      mul_le_mul_of_nonneg_left hp hupper.le
    _ = upper * (4 : ℝ) ^ ((d : ℝ) + 2 * s) *
        ‖h‖ ^ ((d : ℝ) + 2 * s) := by rw [mul_assoc]

/-- Uniform far-field integrability and decay of the actual symmetric second
difference of a continuous compactly supported signed test. Only positive
dimension, positive order and positive upper ellipticity are assumed; in
particular there is no `s < 1` or `d > 2 * s` restriction. -/
theorem compactTest_kernel_far_decay
    {d : ℕ} (hd : 0 < d) {s upper : ℝ} (hs : 0 < s)
    (hupper : 0 < upper) (φ : Space d → ℝ)
    (hφ : Continuous φ) (hcompact : HasCompactSupport φ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (lower : ℝ) (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        ∀ x : Space d, 2 * R ≤ ‖x‖ →
          Integrable (fun h : Space d =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal) volume ∧
          |∫ h : Space d,
            (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal| ≤
            C / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by
  obtain ⟨R, hR, hsupp⟩ := hcompact.isBounded.subset_ball_lt 1 (0 : Space d)
  have hsupp_norm : ∀ y : Space d, φ y ≠ 0 → ‖y‖ < R := by
    intro y hy
    have hy_support : y ∈ Function.support φ := hy
    have hy_ball := hsupp (subset_tsupport φ hy_support)
    simpa only [mem_ball, dist_zero_right] using hy_ball
  have hφint : Integrable φ volume := hφ.integrable_of_hasCompactSupport hcompact
  have habs : Integrable (fun y : Space d => |φ y|) volume := hφint.abs
  have hI : 0 ≤ ∫ y : Space d, |φ y| := integral_nonneg (fun y => abs_nonneg (φ y))
  let D : ℝ := (d : ℝ) + 2 * s
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hD : 0 ≤ D := by dsimp [D]; linarith only [hdreal, hs]
  refine ⟨R, hR.le, 2 * upper * (4 : ℝ) ^ D * (∫ y : Space d, |φ y|),
    by positivity, ?_⟩
  intro lower K0 hK x hx
  have hzero : φ x = 0 := by
    by_contra hn
    have hsmall := hsupp_norm x hn
    linarith only [hR, hx, hsmall]
  let A : ℝ := upper * (4 : ℝ) ^ D / (1 + ‖x‖) ^ D
  have hslice : Measurable (fun h : Space d => K0 0 h) := by
    have hmap : Measurable (fun h : Space d => ((0 : ℝ), (0 : Space d), h)) := by
      fun_prop
    have hcomp := hK.1.comp hmap
    change Measurable (fun h : Space d => K0 0 h) at hcomp
    exact hcomp
  have hdelta : Continuous (fun h : Space d =>
      2 * φ x - φ (x + h) - φ (x - h)) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun h : Space d =>
      (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal) volume :=
    (hdelta.measurable.mul hslice.ennreal_toReal).aestronglyMeasurable
  have hplus : Integrable (fun h : Space d => |φ (x + h)|) volume :=
    habs.comp_add_left x
  have hminus : Integrable (fun h : Space d => |φ (x - h)|) volume :=
    habs.comp_sub_left x
  have hmajor : Integrable (fun h : Space d =>
      A * (|φ (x + h)| + |φ (x - h)|)) volume :=
    (hplus.add hminus).const_mul A
  have hbound : ∀ h : Space d,
      |(2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal| ≤
        A * (|φ (x + h)| + |φ (x - h)|) := by
    intro h
    have hterm : ∀ y : Space d, ‖x‖ ≤ ‖y‖ + ‖h‖ →
        |φ y| * (K0 0 h).toReal ≤ A * |φ y| := by
      intro y hxy
      by_cases hy : φ y = 0
      · simp only [hy, abs_zero, zero_mul, mul_zero, le_refl]
      · have hyr := hsupp_norm y hy
        have hh : 0 < ‖h‖ := by linarith only [hR, hx, hyr, hxy]
        have hscale : 1 + ‖x‖ ≤ 4 * ‖h‖ := by
          linarith only [hR, hx, hyr, hxy]
        have hk : (K0 0 h).toReal ≤ A :=
          compactTest_kernel_upper_of_far_displacement K0 hK hupper hD x h hh hscale
        calc
          |φ y| * (K0 0 h).toReal ≤ |φ y| * A :=
            mul_le_mul_of_nonneg_left hk (abs_nonneg (φ y))
          _ = A * |φ y| := mul_comm _ _
    have hgeom_plus : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x + h) h
    have hgeom_minus : ‖x‖ ≤ ‖x - h‖ + ‖h‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - h) h
    have hdelta_bound : |2 * φ x - φ (x + h) - φ (x - h)| ≤
        |φ (x + h)| + |φ (x - h)| := by
      rw [hzero]
      simpa only [mul_zero, zero_sub, abs_neg] using
        (abs_sub (-(φ (x + h))) (φ (x - h)))
    calc
      |(2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal| =
          |2 * φ x - φ (x + h) - φ (x - h)| * (K0 0 h).toReal := by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ (|φ (x + h)| + |φ (x - h)|) * (K0 0 h).toReal :=
        mul_le_mul_of_nonneg_right hdelta_bound ENNReal.toReal_nonneg
      _ = |φ (x + h)| * (K0 0 h).toReal + |φ (x - h)| * (K0 0 h).toReal :=
        add_mul _ _ _
      _ ≤ A * |φ (x + h)| + A * |φ (x - h)| :=
        add_le_add (hterm (x + h) hgeom_plus) (hterm (x - h) hgeom_minus)
      _ = A * (|φ (x + h)| + |φ (x - h)|) := (mul_add _ _ _).symm
  have hbound_ae : ∀ᵐ h : Space d,
      ‖(2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal‖ ≤
        A * (|φ (x + h)| + |φ (x - h)|) := by
    exact Filter.Eventually.of_forall (fun h => by
      simpa only [Real.norm_eq_abs] using hbound h)
  refine ⟨hmajor.mono' hmeas hbound_ae, ?_⟩
  calc
    |∫ h : Space d,
        (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal| ≤
        ∫ h : Space d, A * (|φ (x + h)| + |φ (x - h)|) := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le hmajor hbound_ae)
    _ = A * ((∫ y : Space d, |φ y|) + (∫ y : Space d, |φ y|)) := by
      rw [integral_const_mul, integral_add hplus hminus,
        integral_add_left_eq_self (fun y : Space d => |φ y|) x,
        integral_sub_left_eq_self (fun y : Space d => |φ y|) volume x]
    _ = (2 * upper * (4 : ℝ) ^ D * (∫ y : Space d, |φ y|)) /
        (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by
      dsimp [A, D]
      ring

end MathLeanDirichletHeatKernelBounds.Internal
