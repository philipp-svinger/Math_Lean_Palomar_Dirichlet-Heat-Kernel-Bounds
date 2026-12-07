/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineIntegralBudget
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The double radius used for the half-line equation retains the single-radius data budget. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Filter
open scoped ENNReal

private theorem smul_single_real (a t : ℝ) :
    a • (PiLp.single 2 (0 : Fin 1) t : Space 1) = PiLp.single 2 (0 : Fin 1) (a * t) := by
  ext i
  obtain rfl := Subsingleton.elim i (0 : Fin 1)
  simp

private theorem positive_dilation_weighted {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    {u : Space 1 → ℝ} (hu : Continuous u) :
    weightedTailNorm s (fun z => u (a • z)) ≤ ENNReal.ofReal a⁻¹ *
      ENNReal.ofReal ((1 + a) ^ (1 + 2 * s)) * weightedTailNorm s u := by
  have hS (x : Space 1) :
      spatialAffine 0 a ha (LinearIsometryEquiv.refl ℝ (Space 1)) x = a • x := by
    change (0 : Space 1) + a • x = a • x
    exact zero_add _
  simpa only [hS, pow_one,
    Nat.cast_one, norm_zero, add_zero] using
    weightedTailNorm_spatialAffine_le Nat.zero_lt_one s hs u hu.measurable 0 a ha
      (LinearIsometryEquiv.refl ℝ (Space 1))

/-- The weighted mass of the profile on the equation scale `2R` is controlled
by ordinary scalar integrals split at the observation scale `R`. -/
theorem halfline_double_radius_weightedTailNorm_le {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (u : Space 1 → ℝ) (hu : Continuous u) (hfin : weightedTailNorm s u < ⊤)
    (hz : ∀ᵐ z ∂(volume : Measure (Space 1)), z 0 ≤ 0 → u z = 0) :
    let v (t : ℝ) := u (PiLp.single 2 (0 : Fin 1) t)
    (weightedTailNorm s (fun z => u ((2 * R) • z))).toReal ≤
      (2 : ℝ)⁻¹ * (3 : ℝ) ^ (1 + 2 * s) *
        (R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
          R ^ (2 * s) * ∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s)) := by
  intro v
  let w (z : Space 1) := u (R • z)
  have hw : Continuous w := hu.comp (continuous_const_smul R)
  have hv : Continuous v := by
    have h : v = fun t : ℝ => u (t • (PiLp.single 2 (0 : Fin 1) 1 : Space 1)) := by
      funext t
      simp only [v, smul_single_real, mul_one]
    rw [h]
    exact hu.comp (by fun_prop)
  have hzv : ∀ᵐ t ∂volume, t ≤ 0 → v t = 0 := by
    have h := one_dimensional_coordinate_measurePreserving.2.quasiMeasurePreserving.ae hz
    simpa only [v, PiLp.single_eq_same] using h
  have hfv : (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ :=
    (one_dimensional_weightedTailNorm_eq_scalar s u) ▸ hfin
  have hsmall := halfline_scaled_weighted_mass_toReal_le hs hR hv hzv hfv
  have hwiden := positive_dilation_weighted (s := s) (a := 2) hs (by norm_num) hw
  have hscaledfin : weightedTailNorm s w < ⊤ :=
    (positive_dilation_weighted hs hR hu).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hfin)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      hscaledfin).ne hwiden
  have hW : (weightedTailNorm s w).toReal =
      (∫⁻ t : ℝ, ENNReal.ofReal (|v (R * t)| / (1 + |t|) ^ (1 + 2 * s))).toReal := by
    rw [one_dimensional_weightedTailNorm_eq_scalar]
    simp only [w, smul_single_real, v]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), hW] at hreal
  simp only [w, smul_smul, mul_comm R (2 : ℝ), show (1 + 2 : ℝ) = 3 by norm_num] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
