/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.LogarithmicTestPair
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Integrated reciprocal-test coercivity. Integrability of the logarithmic
energy is a conclusion; only the original signed pairing and cutoff energy
are assumed integrable. Actual weak-equation testing remains a later step. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Filter

theorem logarithmic_pair_energy_integrable_and_le
    {α : Type*} [MeasurableSpace α] (μ : Measure (α × α))
    (U τ : α → ℝ) (hU : Measurable U) (hτ : Measurable τ)
    (hUpos : ∀ x, 0 < U x) (hτnonneg : ∀ x, 0 ≤ τ x)
    (k : α → α → ℝ) (hkmeas : Measurable (fun z : α × α => k z.1 z.2))
    (hk : ∀ x y, 0 ≤ k x y)
    (hpair : Integrable (fun z : α × α =>
      (U z.1 - U z.2) * ((τ z.2)^2 / U z.2 - (τ z.1)^2 / U z.1) * k z.1 z.2) μ)
    (hcut : Integrable (fun z : α × α => (τ z.1 - τ z.2)^2 * k z.1 z.2) μ) :
    Integrable (fun z : α × α => min ((τ z.1)^2) ((τ z.2)^2) *
      (Real.log (U z.1 / τ z.1) - Real.log (U z.2 / τ z.2))^2 * k z.1 z.2) μ ∧
    (1 / 4 : ℝ) * (∫ z : α × α, min ((τ z.1)^2) ((τ z.2)^2) *
      (Real.log (U z.1 / τ z.1) - Real.log (U z.2 / τ z.2))^2 * k z.1 z.2 ∂μ) ≤
      (∫ z : α × α, (U z.1 - U z.2) *
        ((τ z.2)^2 / U z.2 - (τ z.1)^2 / U z.1) * k z.1 z.2 ∂μ) +
        3 * (∫ z : α × α, (τ z.1 - τ z.2)^2 * k z.1 z.2 ∂μ) := by
  let L : α × α → ℝ := fun z => min ((τ z.1)^2) ((τ z.2)^2) *
    (Real.log (U z.1 / τ z.1) - Real.log (U z.2 / τ z.2))^2 * k z.1 z.2
  let E : α × α → ℝ := fun z => (U z.1 - U z.2) *
    ((τ z.2)^2 / U z.2 - (τ z.1)^2 / U z.1) * k z.1 z.2
  let C : α × α → ℝ := fun z => (τ z.1 - τ z.2)^2 * k z.1 z.2
  have hLm : Measurable L := by
    have hlog : Measurable (fun x => Real.log (U x / τ x)) :=
      Real.measurable_log.comp (hU.div hτ)
    exact (((hτ.comp measurable_fst).pow_const 2).min
      ((hτ.comp measurable_snd).pow_const 2)).mul
        (((hlog.comp measurable_fst).sub (hlog.comp measurable_snd)).pow_const 2)
      |>.mul hkmeas
  have hL0 (z : α × α) : 0 ≤ L z := by
    exact mul_nonneg (mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _)) (hk _ _)
  have hpoint (z : α × α) : (1 / 4 : ℝ) * L z ≤ E z + 3 * C z := by
    have h := mul_le_mul_of_nonneg_right
      (min_sq_mul_log_div_sub_sq_le_reciprocal_test_pair
        (hUpos z.1) (hUpos z.2) (hτnonneg z.1) (hτnonneg z.2)) (hk z.1 z.2)
    simpa only [L, E, C, add_mul, mul_assoc] using h
  have hi : Integrable (fun z => E z + 3 * C z) μ := hpair.add (hcut.const_mul 3)
  have hLi : Integrable L μ := by
    apply (hi.const_mul 4).mono' hLm.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hL0 z)]
      nlinarith only [hpoint z]
  refine ⟨hLi, ?_⟩
  have h := integral_mono (hLi.const_mul (1 / 4 : ℝ)) hi hpoint
  simpa only [L, E, C, integral_add hpair (hcut.const_mul 3), integral_const_mul] using h

end MathLeanDirichletHeatKernelBounds.Internal.Interior
