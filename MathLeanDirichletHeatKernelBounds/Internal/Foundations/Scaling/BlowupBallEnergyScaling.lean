/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.LocalEnergyAffineTransport
import Mathlib.Tactic.Ring

/-! Exact regional energy scaling for the amplitude used in one-phase blow-ups. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

/-- Amplitude `R^(-s)` cancels the fractional part of the energy scaling,
leaving the inverse volume factor. Only measurability on the actual physical
ball is required; no global Sobolev membership is assumed. -/
theorem fractionalEnergy_blowup_ball {d : ℕ} (s : ℝ)
    (u : Space d → ℝ) (x₀ : Space d) (R L : ℝ) (hR : 0 < R)
    (hu : AEMeasurable u ((volume : Measure (Space d)).restrict (ball x₀ (R * L)))) :
    fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
      (fun x => (R^s)⁻¹*u (x₀+R • x)) =
      ENNReal.ofReal ((R^d)⁻¹) *
        fractionalEnergy s (ball x₀ (R*L)) (ball x₀ (R*L)) u := by
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  have hpre : spatialAffine x₀ R hR O ⁻¹' ball x₀ (R*L) =
      ball (0 : Space d) L := by
    simpa only [spatialAffine_apply, map_zero, smul_zero, add_zero] using
      spatialAffine_preimage_ball x₀ R hR O 0 L
  have he := fractionalEnergy_spatialAffine_aemeasurable s
    (ball x₀ (R*L)) (ball x₀ (R*L)) isOpen_ball.measurableSet
    isOpen_ball.measurableSet u hu x₀ R hR O
  rw [hpre] at he
  have he' : fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
      (fun x => u (x₀+R • x)) =
      ENNReal.ofReal (R^(2*s-d)) *
        fractionalEnergy s (ball x₀ (R*L)) (ball x₀ (R*L)) u := by
    simpa only [spatialAffine_apply, O, LinearIsometryEquiv.coe_refl, id_eq] using he
  have hfactor : ((R^s)⁻¹)^2 * R^(2*s-d) = (R^d)⁻¹ := by
    calc
      ((R^s)⁻¹)^2 * R^(2*s-d) = R^(-s)*R^(-s)*R^(2*s-d) := by
        rw [Real.rpow_neg hR.le, pow_two]
      _ = R^((-s + -s)+(2*s-d)) := by
        rw [Real.rpow_add hR, Real.rpow_add hR]
      _ = R^(-(d : ℝ)) := by congr 1; ring
      _ = (R^d)⁻¹ := by rw [Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [fractionalEnergy_smul, he', ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg ((R^s)⁻¹)), hfactor]

/-- A physical regional energy budget with volume growth becomes a uniform
budget on a fixed blow-up ball. All scaling factors are retained exactly. -/
theorem fractionalEnergy_blowup_ball_le {d : ℕ} (s : ℝ)
    (u : Space d → ℝ) (x₀ : Space d) (R L A : ℝ) (hR : 0 < R)
    (hu : AEMeasurable u ((volume : Measure (Space d)).restrict (ball x₀ (R * L))))
    (hfinite : fractionalEnergy s (ball x₀ (R * L)) (ball x₀ (R * L)) u < ⊤)
    (hbound : (fractionalEnergy s (ball x₀ (R * L)) (ball x₀ (R * L)) u).toReal ≤
      A * (R * L) ^ d) :
    fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
      (fun x => (R^s)⁻¹*u (x₀+R • x)) < ⊤ ∧
      (fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
        (fun x => (R^s)⁻¹*u (x₀+R • x))).toReal ≤ A*L^d := by
  rw [fractionalEnergy_blowup_ball s u x₀ R L hR hu]
  refine ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite, ?_⟩
  have hRd : 0 < R^d := pow_pos hR d
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hRd.le)]
  calc
    (R^d)⁻¹*(fractionalEnergy s (ball x₀ (R*L)) (ball x₀ (R*L)) u).toReal ≤
        (R^d)⁻¹*(A*(R*L)^d) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hRd.le)
    _ = A*L^d := by
      rw [mul_pow]
      calc
        (R^d)⁻¹*(A*(R^d*L^d)) = ((R^d)⁻¹*R^d)*(A*L^d) := by ring
        _ = A*L^d := by rw [inv_mul_cancel₀ hRd.ne', one_mul]

end MathLeanDirichletHeatKernelBounds.Internal
