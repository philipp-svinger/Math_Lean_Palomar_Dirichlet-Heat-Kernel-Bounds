/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Literal truncations removing a positive ball around the singular origin.
These differ from the existing short-jump truncation. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Removing a positive ball makes the actual kernel slice integrable.
Only its upper bound and positive order are needed for this assertion. -/
theorem integrable_kernel_slice_away_zero {d : ℕ} {s lower upper ε : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hupper : 0 ≤ upper) (hε : 0 < ε)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0)) :
    Integrable ((Metric.ball (0 : Space d) ε)ᶜ.indicator
      (fun h => (K0 0 h).toReal)) volume := by
  have hm : Measurable (fun h : Space d => (K0 0 h).toReal) := by
    have hmap : Measurable (fun h : Space d => ((0 : ℝ), (0 : Space d), h)) := by
      fun_prop
    exact (hK.1.comp hmap).ennreal_toReal
  have hrad := integrableOn_norm_rpow_compl_ball hd
    (a := -((d : ℝ) + 2 * s)) (by linarith) (0 : Space d) hε
  have hi : IntegrableOn (fun h => (K0 0 h).toReal)
      (Metric.ball (0 : Space d) ε)ᶜ volume := by
    apply (hrad.const_mul upper).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_ball.compl)] with h hh
    have hnorm : 0 < ‖h‖ := by
      have hle : ε ≤ ‖h‖ := by simpa only [mem_compl_iff, Metric.mem_ball,
        dist_zero_right, not_lt] using hh
      exact hε.trans_le hle
    have hbound : K0 0 h ≤
        ENNReal.ofReal (upper / ‖h‖ ^ ((d : ℝ) + 2 * s)) := by
      simpa only [zero_sub, norm_neg] using (hK.2.2 0 0 h
        (Ne.symm (norm_pos_iff.mp hnorm))).2
    have hreal := ENNReal.toReal_le_of_le_ofReal
      (div_nonneg hupper (Real.rpow_nonneg hnorm.le _)) hbound
    simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      sub_zero, Real.rpow_neg hnorm.le, div_eq_mul_inv] using hreal
  exact hi.integrable_indicator measurableSet_ball.compl

/-- The literal origin cutoff preserves measurability and evenness of an
actual translation-invariant symmetric kernel slice. -/
theorem measurable_even_kernel_slice_away_zero
    {d : ℕ} {s lower upper : ℝ} (ε : ℝ)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) :
    Measurable ((Metric.ball (0 : Space d) ε)ᶜ.indicator
      (fun h => (K0 0 h).toReal)) ∧
    ∀ h : Space d, (Metric.ball (0 : Space d) ε)ᶜ.indicator
      (fun y => (K0 0 y).toReal) (-h) =
        (Metric.ball (0 : Space d) ε)ᶜ.indicator
          (fun y => (K0 0 y).toReal) h := by
  have hm : Measurable (fun h : Space d => (K0 0 h).toReal) := by
    have hmap : Measurable (fun h : Space d => ((0 : ℝ), (0 : Space d), h)) := by
      fun_prop
    exact (hK.1.comp hmap).ennreal_toReal
  have heven (h : Space d) : K0 0 (-h) = K0 0 h := by
    calc
      K0 0 (-h) = K0 (-h) 0 := hK.2.1 0 0 (-h)
      _ = K0 0 h := by simpa only [neg_add_cancel, zero_add] using (htrans (-h) 0 h).symm
  refine ⟨hm.indicator measurableSet_ball.compl, ?_⟩
  intro h
  have hmem : -h ∈ (Metric.ball (0 : Space d) ε)ᶜ ↔
      h ∈ (Metric.ball (0 : Space d) ε)ᶜ := by
    simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_neg]
  by_cases hh : h ∈ (Metric.ball (0 : Space d) ε)ᶜ
  · rw [Set.indicator_of_mem hh, Set.indicator_of_mem (hmem.mpr hh), heven]
  · rw [Set.indicator_of_notMem hh,
      Set.indicator_of_notMem (fun hn => hh (hmem.mp hn))]

end MathLeanDirichletHeatKernelBounds.Internal
