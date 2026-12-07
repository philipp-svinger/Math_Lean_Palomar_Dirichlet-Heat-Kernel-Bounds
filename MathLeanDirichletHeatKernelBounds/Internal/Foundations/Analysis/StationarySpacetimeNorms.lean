/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact product-space L² norms of stationary functions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

/-- The stationary product norm includes the square root of the actual time
measure, and holds for extended-valued norms without a finiteness premise. -/
theorem eLpNorm_stationary_two {d : ℕ} (I : Set ℝ) (D : Set (Space d))
    (u : Space d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict D)) :
    eLpNorm (fun z : SpaceTime d => u z.2) 2 (volume.restrict (I ×ˢ D)) =
      (volume I) ^ (1 / 2 : ℝ) * eLpNorm u 2 (volume.restrict D) := by
  let v : Space d → ℝ := hu.mk u
  have hv : Measurable v := hu.measurable_mk
  have huv : u =ᵐ[volume.restrict D] v := hu.ae_eq_mk
  have hprod : (fun z : SpaceTime d => u z.2) =ᵐ[
      volume.restrict (I ×ˢ D)] (fun z : SpaceTime d => v z.2) := by
    rw [spacetime_restrict_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict I)
      (ν := (volume : Measure (Space d)).restrict D)).ae huv
  have hm : Measurable (fun z : SpaceTime d => v z.2) := hv.comp measurable_snd
  rw [eLpNorm_congr_ae hprod,
    ← mixedLpNorm_two_two_eq_prod I D (fun z : SpaceTime d => v z.2) hm]
  unfold mixedLpNorm
  change eLpNorm (fun _ : ℝ => eLpNorm v 2 (volume.restrict D)) 2
    (volume.restrict I) = _
  rw [eLpNorm_const' _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  simp only [eNorm_eq_self, Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
  rw [← eLpNorm_congr_ae huv, mul_comm]

/-- The stationary L² norm on a parabolic time interval carries precisely
the factor `R^s`, for every positive radius and real order. -/
theorem eLpNorm_stationary_two_backwardInterval {d : ℕ}
    (s t₀ R : ℝ) (hR : 0 < R) (D : Set (Space d))
    (u : Space d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict D)) :
    eLpNorm (fun z : SpaceTime d => u z.2) 2
      (volume.restrict (backwardInterval s t₀ R ×ˢ D)) =
        ENNReal.ofReal (R ^ s) * eLpNorm u 2 (volume.restrict D) := by
  rw [eLpNorm_stationary_two _ D u hu]
  have htime : (volume : Measure ℝ) (backwardInterval s t₀ R) =
      ENNReal.ofReal (R ^ (2 * s)) := by
    rw [backwardInterval, Real.volume_Ioo]
    congr 1
    ring
  rw [htime, ENNReal.ofReal_rpow_of_nonneg
    (Real.rpow_nonneg hR.le _) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← Real.rpow_mul hR.le, show (2 * s) * (1 / 2 : ℝ) = s by ring]

/-- Real-valued stationary norms retain the exact parabolic time factor. -/
theorem eLpNorm_stationary_two_backwardInterval_toReal {d : ℕ}
    (s t₀ R : ℝ) (hR : 0 < R) (D : Set (Space d))
    (u : Space d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict D)) :
    (eLpNorm (fun z : SpaceTime d => u z.2) 2
      (volume.restrict (backwardInterval s t₀ R ×ˢ D))).toReal =
        R ^ s * (eLpNorm u 2 (volume.restrict D)).toReal := by
  rw [eLpNorm_stationary_two_backwardInterval s t₀ R hR D u hu,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]

end MathLeanDirichletHeatKernelBounds.Internal
