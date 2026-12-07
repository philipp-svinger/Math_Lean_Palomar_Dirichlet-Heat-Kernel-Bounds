/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Real finite-exponent moment and norm identities for the Besov iteration. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal NNReal

/-- For positive real exponents, the actual moment is the power of the actual
`eLpNorm`, for an actual almost everywhere strongly measurable function. -/
theorem eLpNorm_real_rpow_eq_lintegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ) (hp : 0 < p) (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p =
      ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ := by
  let pNN : NNReal := ⟨p, hp.le⟩
  have hpNN : pNN ≠ 0 := by
    change (⟨p, hp.le⟩ : NNReal) ≠ 0
    simp [hp.ne']
  have hpReal : (pNN : ℝ) = p := rfl
  rw [ENNReal.ofReal_eq_coe_nnreal hp.le]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := pNN) hpNN hf
  convert h using 1
  · rw [hpReal]; rfl
  · apply lintegral_congr
    intro x
    simp only [Real.eNorm_eq_ofReal_abs, hpReal,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- Finite `MemLp` supplies actual integrability without a finite-measure
assumption; convert the integral only after establishing that fact. -/
theorem memLp_real_moment_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ) (hp : 0 < p) (f : α → ℝ)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun x => |f x| ^ p) μ ∧
      ENNReal.ofReal (∫ x, |f x| ^ p ∂μ) = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hi := hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  have hi' : Integrable (fun x => |f x| ^ p) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hi
  have hmoment := eLpNorm_real_rpow_eq_lintegral μ p hp f hf.aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[μ] (fun x => |f x| ^ p) :=
    Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨hi', ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi' hnonneg, hmoment.symm]

/-- Quantitative moment-to-norm bridge. The hypothesis is the actual moment
bound; finiteness and `MemLp` are consequences. -/
theorem eLpNorm_le_of_rpow_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p M r θ : ℝ) (hp : 0 < p) (hM : 0 ≤ M)
    (hr : 0 ≤ r) (hθ : 0 ≤ θ) (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ)
    (hbound : eLpNorm f (ENNReal.ofReal p) μ ^ p ≤
      ENNReal.ofReal (M * r ^ (p * θ))) :
    MemLp f (ENNReal.ofReal p) μ ∧
      eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (M ^ (1 / p) * r ^ θ) := by
  have hpθ : 0 ≤ p * θ := mul_nonneg hp.le hθ
  have hcoef : 0 ≤ M * r ^ (p * θ) := mul_nonneg hM (Real.rpow_nonneg hr _)
  have hmoment := eLpNorm_real_rpow_eq_lintegral μ p hp f hf
  have hmomentBound : (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ) ≤
      ENNReal.ofReal (M * r ^ (p * θ)) := by rw [← hmoment]; exact hbound
  have henorm : (fun x => ‖f x‖ₑ ^ p) = (fun x => ENNReal.ofReal (|f x| ^ p)) := by
    funext x
    simp only [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hfinite : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) < ∞ := by
    rw [henorm]
    exact lt_of_le_of_lt hmomentBound ENNReal.ofReal_lt_top
  have hnormTop : eLpNorm f (ENNReal.ofReal p) μ < ∞ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top hf).2
      (by simpa only [ENNReal.toReal_ofReal hp.le] using hfinite)
  have hrealPower : (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p ≤ M * r ^ (p * θ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    simpa only [ENNReal.toReal_rpow, ENNReal.toReal_ofReal hcoef] using h
  have hrootEq : (M ^ (1 / p) * r ^ θ) ^ p = M * r ^ (p * θ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hM _) (Real.rpow_nonneg hr _),
      ← Real.rpow_mul hM, ← Real.rpow_mul hr]
    rw [one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one, mul_comm θ p]
  have hroot := hrealPower.trans_eq hrootEq.symm
  have hrealNorm : (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ M ^ (1 / p) * r ^ θ :=
    (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg
      (mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg hr _)) hp).mp hroot
  refine ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)).2 hnormTop, ?_⟩
  calc
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal (eLpNorm f (ENNReal.ofReal p) μ).toReal :=
      (ENNReal.ofReal_toReal hnormTop.ne).symm
    _ ≤ ENNReal.ofReal (M ^ (1 / p) * r ^ θ) := ENNReal.ofReal_le_ofReal hrealNorm

/-- Optional reverse bridge: a finite norm bound produces actual integrability
and the corresponding real-moment bound, with no finiteness of `μ` assumed. -/
theorem real_moment_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p A r θ : ℝ) (hp : 0 < p) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (_hθ : 0 ≤ θ) (f : α → ℝ)
    (hbound : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A * r ^ θ)) :
    MemLp f (ENNReal.ofReal p) μ ∧ Integrable (fun x => |f x| ^ p) μ ∧
      ∫ x, |f x| ^ p ∂μ ≤ A ^ p * r ^ (p * θ) := by
  have hnormTop : eLpNorm f (ENNReal.ofReal p) μ < ∞ :=
    lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  have hmem : MemLp f (ENNReal.ofReal p) μ :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)).2 hnormTop
  obtain ⟨hi, hmoment⟩ := memLp_real_moment_integrable μ p hp f hmem
  have hpow : eLpNorm f (ENNReal.ofReal p) μ ^ p ≤
      ENNReal.ofReal (A ^ p * r ^ (p * θ)) := by
    calc
      _ ≤ ENNReal.ofReal (A * r ^ θ) ^ p := ENNReal.rpow_le_rpow hbound hp.le
      _ = ENNReal.ofReal ((A * r ^ θ) ^ p) :=
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hr _)) hp.le
      _ = ENNReal.ofReal (A ^ p * r ^ (p * θ)) := by
        congr 1
        rw [Real.mul_rpow hA (Real.rpow_nonneg hr _), ← Real.rpow_mul hr, mul_comm θ p]
  have hreal : ENNReal.ofReal (∫ x, |f x| ^ p ∂μ) ≤
      ENNReal.ofReal (A ^ p * r ^ (p * θ)) := by rw [hmoment]; exact hpow
  refine ⟨hmem, hi, ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Real.rpow_nonneg hA p) (Real.rpow_nonneg hr (p * θ)))).mp hreal

end MathLeanDirichletHeatKernelBounds.Internal
