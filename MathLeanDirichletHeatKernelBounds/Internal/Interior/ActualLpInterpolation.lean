/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Actual-function L¹/L² interpolation and the finite L∞ essential-bound route. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- A finite L¹ function with an actual almost-everywhere bound belongs to L²,
with the squared L² norm controlled by the bound times its actual L¹ norm. -/
theorem eLpNorm_two_toReal_sq_le_bound_mul_one {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (u : α → ℝ)
    (hu1 : MemLp u (1 : ℝ≥0∞) μ) (F : ℝ) (_hF : 0 ≤ F)
    (hbound : ∀ᵐ z ∂μ, |u z| ≤ F) :
    MemLp u (2 : ℝ≥0∞) μ ∧
      (eLpNorm u (2 : ℝ≥0∞) μ).toReal ^ 2 ≤
        F * (eLpNorm u (1 : ℝ≥0∞) μ).toReal := by
  have huInt : Integrable u μ := memLp_one_iff_integrable.mp hu1
  have huAbsInt : Integrable (fun z => |u z|) μ := by
    simpa [Real.norm_eq_abs] using huInt.norm
  have huSqMeas : AEStronglyMeasurable (fun z => u z ^ 2) μ := by
    have hsquare : Continuous (fun x : ℝ => x ^ 2) := continuous_pow 2
    exact hsquare.comp_aestronglyMeasurable hu1.aestronglyMeasurable
  have hpoint : ∀ᵐ z ∂μ, u z ^ 2 ≤ F * |u z| := by
    filter_upwards [hbound] with z hz
    rw [← sq_abs]
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hz (abs_nonneg (u z))
  have huMajorant : Integrable (fun z => F * |u z|) μ := huAbsInt.const_mul F
  have huSqInt : Integrable (fun z => u z ^ 2) μ := by
    apply huMajorant.mono' huSqMeas
    filter_upwards [hpoint] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u z))]
    exact hz
  have hu2 : MemLp u (2 : ℝ≥0∞) μ :=
    (memLp_two_iff_integrable_sq hu1.aestronglyMeasurable).2 huSqInt
  have hnormSq : (eLpNorm u (2 : ℝ≥0∞) μ).toReal ^ 2 =
      ∫ z, u z ^ 2 ∂μ := by
    have hIu : 0 ≤ ∫ z, u z ^ 2 ∂μ :=
      integral_nonneg (fun z => sq_nonneg (u z))
    have hformula := hu2.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    norm_num at hformula
    rw [hformula, ENNReal.toReal_ofReal]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hIu]
      norm_num
    · exact Real.rpow_nonneg hIu _
  have hnormOne : (eLpNorm u (1 : ℝ≥0∞) μ).toReal =
      ∫ z, |u z| ∂μ := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hu1.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  have hmass : ∫ z, u z ^ 2 ∂μ ≤ ∫ z, F * |u z| ∂μ :=
    integral_mono_ae huSqInt huMajorant hpoint
  refine ⟨hu2, ?_⟩
  calc
    (eLpNorm u (2 : ℝ≥0∞) μ).toReal ^ 2 = ∫ z, u z ^ 2 ∂μ := hnormSq
    _ ≤ ∫ z, F * |u z| ∂μ := hmass
    _ = F * (eLpNorm u (1 : ℝ≥0∞) μ).toReal := by
      rw [integral_const_mul, ← hnormOne]

/-- A finite extended L∞ norm bounds the actual function almost everywhere.
The finiteness assumption supplies a.e. strong measurability through `MemLp`. -/
theorem ae_abs_le_eLpNorm_top_toReal {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (u : α → ℝ)
    (hfinite : eLpNorm u ∞ μ < ∞) :
    ∀ᵐ z ∂μ, |u z| ≤ (eLpNorm u ∞ μ).toReal := by
  have hu : MemLp u ∞ μ := (memLp_iff_eLpNorm_of_pos (by simp)).2 hfinite
  simpa only [Real.norm_eq_abs, ← toReal_eLpNorm] using
    (ae_le_lpNorm_exponent_top (f := u) (μ := μ) hu)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
