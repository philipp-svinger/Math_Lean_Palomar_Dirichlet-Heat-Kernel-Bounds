/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp

/-! Almost everywhere subsequences from convergence in the existing weighted tail norm. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Strong convergence in the literal extended weighted tail norm gives a strictly
monotone subsequence converging almost everywhere for volume. No finiteness of the
individual norms, positive dimension, or restriction on the real order is needed. -/
theorem exists_strictMono_tendsto_ae_of_weightedTailNorm_tendsto_zero
    {d : ℕ} (s : ℝ) (un : ℕ → Space d → ℝ) (u : Space d → ℝ)
    (hun : ∀ n, AEMeasurable (un n) volume) (hu : AEMeasurable u volume)
    (hzero : Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x))
      atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => un (σ n) x) atTop (𝓝 (u x)) := by
  let w : Space d → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (1 / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))
  let μ : Measure (Space d) := volume.withDensity w
  have hw : Measurable w := by
    exact (by fun_prop : Measurable (fun x : Space d =>
      1 / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))).ennreal_ofReal
  have hden (x : Space d) : 0 < (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hwpos (x : Space d) : 0 < 1 / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
    div_pos zero_lt_one (hden x)
  have hμvol : μ ≪ (volume : Measure (Space d)) :=
    withDensity_absolutelyContinuous volume w
  have hvolμ : (volume : Measure (Space d)) ≪ μ :=
    withDensity_absolutelyContinuous' hw.aemeasurable
      (Filter.Eventually.of_forall fun x =>
        ne_of_gt (ENNReal.ofReal_pos.mpr (hwpos x)))
  have hnorm (f : Space d → ℝ) (hf : AEMeasurable f volume) :
      eLpNorm f 1 μ = weightedTailNorm s f := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hf.mono_ac hμvol).aestronglyMeasurable]
    change (∫⁻ x, ‖f x‖ₑ ∂volume.withDensity w) = weightedTailNorm s f
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hf.eNorm]
    unfold weightedTailNorm
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (1 / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) * ‖f x‖ₑ = _
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (hwpos x).le]
    congr 1
    simp only [div_eq_mul_inv, one_mul, mul_comm]
  have hnorm_sub (n : ℕ) :
      eLpNorm (un n - u) 1 μ = weightedTailNorm s (fun x => un n x - u x) :=
    hnorm (fun x => un n x - u x) ((hun n).sub hu)
  have hLp : Tendsto (fun n => eLpNorm (un n - u) 1 μ) atTop (𝓝 0) := by
    simpa only [hnorm_sub] using hzero
  have hmeasure : TendstoInMeasure μ un atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hLp
  obtain ⟨σ, hσ, hae⟩ := hmeasure.exists_seq_tendsto_ae
  exact ⟨σ, hσ, hvolμ.ae_le hae⟩

end MathLeanDirichletHeatKernelBounds.Internal
