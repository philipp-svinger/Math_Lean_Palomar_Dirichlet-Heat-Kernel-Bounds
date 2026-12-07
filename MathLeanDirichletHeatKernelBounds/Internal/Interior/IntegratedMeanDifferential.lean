/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith

/-! A real-variable consequence of an all-endpoints integrated mean estimate. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- An all-endpoints integrated dissipation inequality makes the drift-corrected
mean antitone, and its dissipation density is bounded by the negative derivative
almost everywhere. The AE assertions use the open time interval, so endpoint
values of the integrable density are immaterial. -/
theorem integrated_mean_differential
    {a b c C : ℝ} (hab : a < b) (hc : 0 < c) (_hC : 0 ≤ C)
    (V D : ℝ → ℝ)
    (hV : AbsolutelyContinuousOnInterval V a b)
    (hD : IntegrableOn D (Ioo a b) volume)
    (hD_nonneg : 0 ≤ᵐ[volume.restrict (Ioo a b)] D)
    (hmean : ∀ r t : ℝ, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
      V t - V r + c * (∫ x in r..t, D x) ≤ C * (t - r)) :
    AbsolutelyContinuousOnInterval (fun t => V t - C * t) a b ∧
    AntitoneOn (fun t => V t - C * t) (Icc a b) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      c * D t ≤ -deriv (fun t => V t - C * t) t := by
  have hDab : IntervalIntegrable D volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hD
  let P : ℝ → ℝ := fun t => ∫ x in a..t, D x
  let W : ℝ → ℝ := fun t => V t - C * t
  let F : ℝ → ℝ := fun t => W t + c * P t
  have hW_ac : AbsolutelyContinuousOnInterval W a b := by
    have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) a b :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    simpa only [W, Pi.sub_def] using hV.sub (hid.const_mul C)
  have hD_subinterval (t : ℝ) (ht : t ∈ Icc a b) :
      IntervalIntegrable D volume a t :=
    hDab.mono_set (by
      simpa only [uIcc_of_le ht.1, uIcc_of_le hab.le] using
        (Icc_subset_Icc_right ht.2 : Icc a t ⊆ Icc a b))
  have hP_sub (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) :
      P t - P r = ∫ x in r..t, D x := by
    dsimp [P]
    exact intervalIntegral.integral_interval_sub_left
      (hD_subinterval t ht) (hD_subinterval r hr)
  have hD_integral_nonneg (r t : ℝ) (hr : r ∈ Icc a b)
      (ht : t ∈ Icc a b) (hrt : r ≤ t) : 0 ≤ ∫ x in r..t, D x := by
    have hsub : Ioo r t ⊆ Ioo a b := by
      intro x hx
      exact ⟨lt_of_le_of_lt hr.1 hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    have hae : 0 ≤ᵐ[volume.restrict (Ioo r t)] D :=
      hD_nonneg.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hset : 0 ≤ ∫ x in Ioo r t, D x ∂volume :=
      setIntegral_nonneg_of_ae_restrict hae
    simpa only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
      using hset
  have hW_antitone : AntitoneOn W (Icc a b) := by
    intro r hr t ht hrt
    have hI := hD_integral_nonneg r t hr ht hrt
    have hmean' := hmean r t hr ht hrt
    have hcI : 0 ≤ c * (∫ x in r..t, D x) := mul_nonneg hc.le hI
    dsimp [W]
    nlinarith [hmean', hcI]
  have hF_antitone : AntitoneOn F (Icc a b) := by
    intro r hr t ht hrt
    have hmean' := hmean r t hr ht hrt
    rw [← hP_sub r t hr ht] at hmean'
    dsimp [F, W, P]
    nlinarith [hmean']
  have hderiv : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      c * D t ≤ -deriv W t := by
    filter_upwards [ae_restrict_of_ae hW_ac.ae_differentiableAt,
      ae_restrict_of_ae hDab.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with t hWdiff hPderiv ht
    have htcc : t ∈ uIcc a b := by
      rw [uIcc_of_le hab.le]
      exact Ioo_subset_Icc_self ht
    have hW' : HasDerivAt W (deriv W t) t := (hWdiff htcc).hasDerivAt
    have hP' : HasDerivAt P (D t) t := hPderiv htcc a left_mem_uIcc
    have hF' : HasDerivAt F (deriv W t + c * D t) t := by
      simpa only [F, Pi.add_def] using hW'.add (hP'.const_mul c)
    have hF_deriv : deriv F t = deriv W t + c * D t := by
      simpa only [F] using hF'.deriv
    have hF_anti_open : AntitoneOn F (Ioo a b) :=
      hF_antitone.mono Ioo_subset_Icc_self
    have hF_nonpos : deriv F t ≤ 0 := by
      rw [← derivWithin_of_isOpen isOpen_Ioo ht]
      exact hF_anti_open.derivWithin_nonpos
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa only [W] using hW_ac
  · simpa only [W] using hW_antitone
  · simpa only [W] using hderiv

end MathLeanDirichletHeatKernelBounds.Internal.Interior
