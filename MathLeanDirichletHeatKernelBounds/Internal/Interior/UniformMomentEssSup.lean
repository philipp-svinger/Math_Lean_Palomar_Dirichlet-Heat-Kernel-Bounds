/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! The last limiting step of negative-power Moser iteration: actual uniformly
bounded finite moments along an unbounded sequence give the actual essential
supremum bound. No probability or finite-measure assumption is needed. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- Uniform actual finite moments with exponents tending to infinity bound
both the almost-everywhere norm and the actual infinity norm. -/
theorem ae_norm_le_and_eLpNorm_top_le_of_unbounded_moments
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E) (p : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hpTop : Tendsto p atTop atTop)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ n, eLpNorm f (ENNReal.ofReal (p n)) μ ≤ ENNReal.ofReal B) :
    (∀ᵐ x ∂μ, ‖f x‖ ≤ B) ∧ eLpNorm f ∞ μ ≤ ENNReal.ofReal B := by
  have hAE : ∀ᵐ x ∂μ, ‖f x‖ ≤ B := by
    apply (ae_le_const_iff_forall_gt_measure_zero (fun x => ‖f x‖) B).2
    intro b hb
    have hb0 : 0 < b := lt_of_le_of_lt hB hb
    have hset : {x | ENNReal.ofReal b ≤ ‖f x‖ₑ} = {x | b ≤ ‖f x‖} := by
      ext x
      change ENNReal.ofReal b ≤ ‖f x‖ₑ ↔ b ≤ ‖f x‖
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
    have hlevel (n : ℕ) :
        μ {x | b ≤ ‖f x‖} ≤ ENNReal.ofReal ((B / b) ^ (p n)) := by
      have hp0 : ENNReal.ofReal (p n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (hp n)
      have hpt : ENNReal.ofReal (p n) ≠ ∞ := ENNReal.ofReal_ne_top
      have hbne : ENNReal.ofReal b ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hb0
      have hmarkov := meas_ge_le_mul_pow_eLpNorm_eNorm μ hp0 hpt hbne
        (by simp : ENNReal.ofReal b = ∞ → μ {x | ‖f x‖ₑ = ∞} = 0)
      rw [hset, ENNReal.toReal_ofReal (hp n).le] at hmarkov
      calc
        μ {x | b ≤ ‖f x‖} ≤ (ENNReal.ofReal b)⁻¹ ^ (p n) *
            eLpNorm f (ENNReal.ofReal (p n)) μ ^ (p n) := hmarkov
        _ ≤ (ENNReal.ofReal b)⁻¹ ^ (p n) * ENNReal.ofReal B ^ (p n) := by
          gcongr <;> first | exact (hp n).le | exact hbound n
        _ = ENNReal.ofReal ((B / b) ^ (p n)) := by
          rw [← ENNReal.ofReal_inv_of_pos hb0,
            ← ENNReal.mul_rpow_of_nonneg _ _ (hp n).le,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hb0.le),
            ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg (inv_nonneg.mpr hb0.le) hB) (hp n).le]
          congr 1
          congr 1
          ring
    have hratio0 : 0 ≤ B / b := div_nonneg hB hb0.le
    have hratio1 : B / b < 1 := (div_lt_one hb0).2 hb
    have hlim : Tendsto (fun n => ENNReal.ofReal ((B / b) ^ (p n))) atTop (𝓝 0) := by
      have hreal := (tendsto_rpow_atTop_of_base_lt_one (B / b)
        (by linarith) hratio1).comp hpTop
      simpa using ENNReal.tendsto_ofReal hreal
    exact le_antisymm (ge_of_tendsto' hlim hlevel) zero_le
  refine ⟨hAE, ?_⟩
  have hf : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top
      (lt_of_le_of_lt (hbound 0) ENNReal.ofReal_lt_top).ne
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_bound hAE

end MathLeanDirichletHeatKernelBounds.Internal.Interior
