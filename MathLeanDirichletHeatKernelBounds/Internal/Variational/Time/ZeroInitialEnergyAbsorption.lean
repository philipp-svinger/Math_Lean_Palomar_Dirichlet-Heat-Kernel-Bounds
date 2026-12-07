/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Absorption of a uniform endpoint energy inequality with zero initial data.
This is a generic trace lemma; applications must produce the endpoint inequality
from the actual equation. The compact trace supremum includes its factor `1/2`.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped Interval

/-- A nonnegative form and a uniform endpoint inequality control the same
continuous trace and full energy. The endpoint inequality is an explicit premise
of this generic absorption lemma, not a premise of a source-facing PDE result. -/
theorem zeroInitial_energy_absorption
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b lambda epsilon Y B : ℝ}
    (hab : a ≤ b) (hlambda : 0 < lambda)
    (hepsilon1 : epsilon ≤ 1 / 16)
    (hepsilonLambda : epsilon ≤ lambda / 16)
    (hY : 0 ≤ Y)
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (F : ℝ → ℝ)
    (hF0 : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ F t)
    (hcoercive : (lambda / 2) * Y ≤ ∫ t in Ioo a b, F t)
    (hendpoint : ∀ e ∈ Icc a b,
      ‖h e‖ ^ 2 / 2 + (∫ t in a..e, F t) ≤
        epsilon * (2 * traceWeightedSup a b (fun _ => 1) h + Y) + B) :
    2 * traceWeightedSup a b (fun _ => 1) h + Y ≤
      (8 + 8 / lambda) * B := by
  let X := traceWeightedSup a b (fun _ => 1) h
  have hspec := traceWeightedSup_spec hab (fun _ : ℝ => (1 : ℝ)) continuous_const h hh
  have hX : 0 ≤ X := hspec.1
  obtain ⟨e, he, hmax⟩ := hspec.2.2
  have hform0 : 0 ≤ ∫ t in a..e, F t := by
    rw [intervalIntegral.integral_of_le he.1, integral_Ioc_eq_integral_Ioo]
    apply integral_nonneg_of_ae
    exact hF0.filter_mono (ae_mono (Measure.restrict_mono
      (show Ioo a e ⊆ Ioo a b from fun t ht => ⟨ht.1, ht.2.trans_le he.2⟩) le_rfl))
  have hXendpoint : X ≤ epsilon * (2 * X + Y) + B := by
    have heq : X = ‖h e‖ ^ 2 / 2 := by
      simpa only [one_pow, one_mul] using hmax
    have hbound := hendpoint e he
    change ‖h e‖ ^ 2 / 2 + (∫ t in a..e, F t) ≤
      epsilon * (2 * X + Y) + B at hbound
    linarith only [hbound, hform0, heq]
  have hYendpoint : (lambda / 2) * Y ≤ epsilon * (2 * X + Y) + B := by
    have hbound := hendpoint b ⟨hab, le_rfl⟩
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hbound
    change ‖h b‖ ^ 2 / 2 + (∫ t in Ioo a b, F t) ≤
      epsilon * (2 * X + Y) + B at hbound
    linarith only [hbound, hcoercive, sq_nonneg (‖h b‖)]
  have hsmallX : 4 * epsilon * X ≤ X / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hepsilon1 hX
    linarith only [hmul]
  have hsmallY : 2 * epsilon * Y ≤ lambda * Y / 8 := by
    have hmul := mul_le_mul_of_nonneg_right hepsilonLambda hY
    linarith only [hmul]
  have hsum : X / 2 + lambda * Y / 4 ≤ 2 * B := by
    have hlambdaY : 0 ≤ lambda * Y := mul_nonneg hlambda.le hY
    nlinarith only [hXendpoint, hYendpoint, hsmallX, hsmallY, hX, hlambdaY]
  have hXB : 2 * X ≤ 8 * B := by
    have hlambdaY : 0 ≤ lambda * Y := mul_nonneg hlambda.le hY
    linarith only [hsum, hlambdaY]
  have hYB : Y ≤ (8 / lambda) * B := by
    calc
      Y ≤ (8 * B) / lambda := (le_div_iff₀ hlambda).2 (by nlinarith only [hsum, hX])
      _ = (8 / lambda) * B := by ring
  calc
    2 * X + Y ≤ 8 * B + (8 / lambda) * B := add_le_add hXB hYB
    _ = (8 + 8 / lambda) * B := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational
