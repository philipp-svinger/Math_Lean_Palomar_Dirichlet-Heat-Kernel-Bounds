/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FunProp

/-! Real integral consequences of the existing extended weighted tail norm. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Finite weighted tail norm gives absolute integrability of its literal
nonnegative real integrand. -/
theorem integrable_weightedTailIntegrand {d : ℕ} (s : ℝ) (u : Space d → ℝ)
    (hu : AEMeasurable u volume) (hfinite : weightedTailNorm s u < ⊤) :
    Integrable (fun x => |u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) volume := by
  have hm : AEStronglyMeasurable
      (fun x => |u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) volume := by
    apply AEMeasurable.aestronglyMeasurable
    exact (continuous_abs.measurable.comp_aemeasurable hu).div
      ((by fun_prop : Measurable (fun x : Space d =>
        (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))).aemeasurable)
  have hnonneg : 0 ≤ᵐ[volume]
      (fun x : Space d => |u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) :=
    Filter.Eventually.of_forall fun x =>
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  exact (lintegral_ofReal_ne_top_iff_integrable hm hnonneg).mp hfinite.ne

/-- The finite extended weighted norm agrees with the genuine real integral. -/
theorem weightedTailNorm_toReal_eq_integral {d : ℕ} (s : ℝ) (u : Space d → ℝ)
    (hu : AEMeasurable u volume) (hfinite : weightedTailNorm s u < ⊤) :
    (weightedTailNorm s u).toReal =
      ∫ x, |u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by
  have hi := integrable_weightedTailIntegrand s u hu hfinite
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x =>
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
    hi.aestronglyMeasurable).symm

/-- Convergence to zero in the existing extended weighted tail norm implies
convergence of the actual finite weighted absolute integrals. -/
theorem weightedTailNorm_tendsto_zero_integral {d : ℕ} (s : ℝ)
    (u : ℕ → Space d → ℝ) (hu : ∀ n, AEMeasurable (u n) volume)
    (hfinite : ∀ n, weightedTailNorm s (u n) < ⊤)
    (hzero : Tendsto (fun n => weightedTailNorm s (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |u n x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))
      atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero
  simp only [ENNReal.toReal_zero] at h
  exact h.congr' (Filter.Eventually.of_forall fun n =>
    weightedTailNorm_toReal_eq_integral s (u n) (hu n) (hfinite n))

/-- Differences of two finite weighted-tail functions have finite weighted
norm. This supplies the finiteness needed when strong convergence is stated
using the existing extended norm. -/
theorem weightedTailNorm_sub_lt_top {d : ℕ} (s : ℝ) (u v : Space d → ℝ)
    (hu : AEMeasurable u volume) (hv : AEMeasurable v volume)
    (huf : weightedTailNorm s u < ⊤) (hvf : weightedTailNorm s v < ⊤) :
    weightedTailNorm s (fun x => u x - v x) < ⊤ := by
  have hneg : weightedTailNorm s (fun x => -v x) = weightedTailNorm s v := by
    unfold weightedTailNorm
    simp only [abs_neg]
  have hle : weightedTailNorm s (fun x => u x - v x) ≤
      weightedTailNorm s u + weightedTailNorm s v := by
    have h := weightedTailNorm_add_le_ae s hu hv.neg
    change weightedTailNorm s (fun x => u x + -v x) ≤
      weightedTailNorm s u + weightedTailNorm s (fun x => -v x) at h
    rw [hneg] at h
    simpa only [sub_eq_add_neg] using h
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨huf, hvf⟩)

end MathLeanDirichletHeatKernelBounds.Internal
