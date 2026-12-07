/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughHalflineIntegralBudget
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.InteractionLiftAffineTransport
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity

/-! The scalar interval budget also controls the weighted mass at a fixed multiple of its radius. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set
open scoped ENNReal

/-- For any fixed positive factor, the weighted mass of the dilated rough
profile is finite and is bounded by the actual average and exterior integral
at the original observation radius. -/
theorem rough_halfline_weighted_budget_dilation {s R c : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hc : 0 < c) {v : ℝ → ℝ} (hv : AEMeasurable v (volume : Measure ℝ))
    (hzero : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hfin : (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤) :
    let N := weightedTailNorm s (fun x : Space 1 => v ((c * R) * x 0))
    N < ⊤ ∧ N.toReal ≤ c⁻¹ * (1 + c) ^ (1 + 2 * s) *
      (R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
        R ^ (2 * s) * ∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s)) := by
  intro N
  let u (x : Space 1) := v (R * x 0)
  have hu : AEMeasurable u (volume : Measure (Space 1)) :=
    hv.comp_quasiMeasurePreserving
      ((Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hR.ne').comp
        one_dimensional_coordinate_measurePreserving.1.quasiMeasurePreserving)
  obtain ⟨_, _, hsmall, hreal⟩ := rough_halfline_scaled_weighted_budget hs hR hv hzero hfin
  have heq : weightedTailNorm s u =
      ∫⁻ t : ℝ, ENNReal.ofReal (|v (R * t)| / (1 + |t|) ^ (1 + 2 * s)) := by
    rw [one_dimensional_weightedTailNorm_eq_scalar]
    simp only [u, PiLp.single_eq_same]
  rw [← heq] at hsmall hreal
  let O := LinearIsometryEquiv.refl ℝ (Space 1)
  have hscaled := weightedTailNorm_spatialAffine_le_aemeasurable Nat.zero_lt_one s hs
    u hu 0 c hc O
  have hpoint (x : Space 1) : u (spatialAffine 0 c hc O x) = v ((c * R) * x 0) := by
    simp only [u, spatialAffine_apply, O, zero_add,
      PiLp.smul_apply, smul_eq_mul, mul_left_comm R c, mul_assoc]
    rfl
  simp only [hpoint, pow_one, Nat.cast_one, norm_zero, add_zero] at hscaled
  have hright := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top : ENNReal.ofReal c⁻¹ < ⊤)
      (ENNReal.ofReal_lt_top : ENNReal.ofReal ((1 + c) ^ (1 + 2 * s)) < ⊤)) hsmall
  refine ⟨hscaled.trans_lt hright, ?_⟩
  have h := ENNReal.toReal_mono hright.ne hscaled
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith : 0 ≤ 1 + c) _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left hreal (by positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
