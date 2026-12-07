/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineSourceTailScaling
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! Finite ordinary integrals for the local and exterior terms of the half-line estimate. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Set
open scoped ENNReal

/-- The weighted hypothesis gives an integrable exterior power on every positive ray. -/
theorem halfline_far_integrable_of_weighted {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    {v : ℝ → ℝ} (hv : Measurable v)
    (hfin : (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ q)) < ⊤) :
    IntegrableOn (fun t => |v t| / |t| ^ q) (Ici R) := by
  let C := (1 + R⁻¹) ^ q
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  have hcomp (t : ℝ) (ht : R ≤ t) :
      |v t| / |t| ^ q ≤ C * (|v t| / (1 + |t|) ^ q) := by
    have ht₀ : 0 < t := hR.trans_le ht
    rw [abs_of_pos ht₀]
    have hmul : 1 ≤ R⁻¹ * t :=
      (inv_mul_cancel₀ hR.ne').symm.le.trans (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hR.le))
    have hbase : 1 + t ≤ (1 + R⁻¹) * t := by rw [add_mul, one_mul]; linarith
    have hp := Real.rpow_le_rpow (by positivity) hbase hq
    rw [Real.mul_rpow (by positivity) ht₀.le] at hp
    have h₁ := Real.rpow_pos_of_pos ht₀ q
    have h₂ := Real.rpow_pos_of_pos (show 0 < 1 + t by positivity) q
    apply (div_le_iff₀ h₁).2
    rw [mul_div_assoc', div_mul_eq_mul_div]
    apply (le_div_iff₀ h₂).2
    calc
      |v t| * (1 + t) ^ q ≤ |v t| * (C * t ^ q) := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _ = _ := by ring
  let F := fun t => ENNReal.ofReal (|v t| / (1 + |t|) ^ q)
  have hbound : (∫⁻ t in Ici R, ENNReal.ofReal (|v t| / |t| ^ q)) ≤
      ENNReal.ofReal C * ∫⁻ t, F t := by
    calc
      _ ≤ ∫⁻ t in Ici R, ENNReal.ofReal C * F t := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_Ici (a := R))] with t ht
        rw [← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (hcomp t ht)
      _ = ENNReal.ofReal C * ∫⁻ t in Ici R, F t := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
  exact (lintegral_ofReal_ne_top_iff_integrable (((continuous_abs.measurable.comp hv).div
    ((continuous_abs.measurable : Measurable (abs : ℝ → ℝ)).pow_const q)).aestronglyMeasurable)
    (Eventually.of_forall fun t => div_nonneg (abs_nonneg (v t)) (Real.rpow_nonneg (abs_nonneg _)
      _))).mp
    (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)).ne

/-- The change of variables in the half-line estimate is valid with real integrals,
including when the original weighted mass or the solution vanishes. -/
theorem halfline_scaled_weighted_mass_toReal_le {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    {v : ℝ → ℝ} (hv : Continuous v) (hz : ∀ᵐ t ∂volume, t ≤ 0 → v t = 0)
    (hfin : (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤) :
    (∫⁻ t : ℝ, ENNReal.ofReal (|v (R * t)| / (1 + |t|) ^ (1 + 2 * s))).toReal ≤
      R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
        R ^ (2 * s) * ∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s) := by
  have hn : IntegrableOn (fun t => |v t|) (Ioo 0 R) :=
    (hv.abs.continuousOn.integrableOn_compact (K := Icc 0 R) isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hf := halfline_far_integrable_of_weighted (by linarith : 0 ≤ 1 + 2 * s) hR hv.measurable hfin
  have h := halfline_scaled_weighted_mass_le_average_add_tail s R hs hR v hz
  rw [← ofReal_integral_eq_lintegral_ofReal hn (Eventually.of_forall fun t => abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun t =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal
    (by positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
