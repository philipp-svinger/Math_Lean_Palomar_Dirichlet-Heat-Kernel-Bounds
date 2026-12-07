/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite geometric measure can be rescaled for normalized moment iteration.
The scale is chosen before any function is introduced. -/

public section
open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- A finite measure admits a positive subprobability rescaling dominated by
itself. This does not normalize or choose any solution-dependent quantity. -/
theorem exists_subprobability_rescaling {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : μ Set.univ < ∞) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      (ENNReal.ofReal c • μ) Set.univ ≤ 1 ∧ ENNReal.ofReal c • μ ≤ μ := by
  let M : ℝ := (μ Set.univ).toReal
  let c : ℝ := (1 + M)⁻¹
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hden : 0 < 1 + M := by linarith
  have hc : 0 < c := inv_pos.mpr hden
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hcENN : ENNReal.ofReal c ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal hc1
  refine ⟨c, hc, hc1, ?_, ?_⟩
  · have hmass : μ Set.univ = ENNReal.ofReal M :=
      (ENNReal.ofReal_toReal hμ.ne).symm
    have hscalar : c * M ≤ 1 := by
      dsimp only [c]
      rw [inv_mul_eq_div, div_le_one hden]
      linarith
    calc
      (ENNReal.ofReal c • μ) Set.univ = ENNReal.ofReal (c * M) := by
        rw [smul_apply, smul_eq_mul, hmass, ← ENNReal.ofReal_mul hc.le]
      _ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hscalar
  · apply Measure.le_iff'.2
    intro S
    change ENNReal.ofReal c * μ S ≤ μ S
    calc
      _ ≤ 1 * μ S := by gcongr
      _ = μ S := one_mul _

/-- Finite positive real exponents retain the exact rescaling factor on every
restricted set. The function need not have an assumed finite norm. -/
theorem eLpNorm_restrict_smul_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (f : α → ℝ) {c p : ℝ}
    (hc : 0 < c) (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) ((ENNReal.ofReal c • μ).restrict S) =
      ENNReal.ofReal (c ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) (μ.restrict S) := by
  rw [Measure.restrict_smul,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hc)]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, smul_eq_mul]
  rw [ENNReal.ofReal_rpow_of_pos hc]

/-- An actual one-gain estimate transfers to a dominated positive rescaling.
The harmless loss is data-only when the original measure is geometric. -/
theorem one_gain_rescaling {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (S T : Set α)
    {c p A : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hp : 0 < p) (hA : 0 ≤ A)
    (q : ℝ≥0∞)
    (hgain : eLpNorm f q (μ.restrict S) ≤
      ENNReal.ofReal A ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) (μ.restrict T)) :
    eLpNorm f q ((ENNReal.ofReal c • μ).restrict S) ≤
      ENNReal.ofReal (A / c) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) ((ENNReal.ofReal c • μ).restrict T) := by
  have hmeasure : ENNReal.ofReal c • μ ≤ μ := by
    apply Measure.le_iff'.2
    intro V
    change ENNReal.ofReal c * μ V ≤ μ V
    calc
      _ ≤ 1 * μ V := by
        gcongr
        simpa using ENNReal.ofReal_le_ofReal hc1
      _ = μ V := one_mul _
  have ha : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  have hAc : 0 ≤ A / c := div_nonneg hA hc.le
  have hfactor : ENNReal.ofReal (A / c) ^ (1 / p) *
      ENNReal.ofReal (c ^ (1 / p)) = ENNReal.ofReal A ^ (1 / p) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hAc ha,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hAc _),
      ← Real.mul_rpow hAc hc.le, div_mul_cancel₀ A hc.ne',
      ENNReal.ofReal_rpow_of_nonneg hA ha]
  calc
    _ ≤ eLpNorm f q (μ.restrict S) :=
      eLpNorm_mono_measure f (Measure.restrict_mono le_rfl hmeasure)
    _ ≤ ENNReal.ofReal A ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) (μ.restrict T) := hgain
    _ = ENNReal.ofReal (A / c) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) ((ENNReal.ofReal c • μ).restrict T) := by
      rw [eLpNorm_restrict_smul_ofReal μ T f hc hp, ← mul_assoc, hfactor]

/-- The original restricted norm is recovered exactly from a positive
rescaling, including when either norm is infinite. -/
theorem eLpNorm_restrict_eq_rescaled_norm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (f : α → ℝ) {c p : ℝ}
    (hc : 0 < c) (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) (μ.restrict S) =
      ENNReal.ofReal (c ^ (-(1 / p))) *
        eLpNorm f (ENNReal.ofReal p) ((ENNReal.ofReal c • μ).restrict S) := by
  rw [eLpNorm_restrict_smul_ofReal μ S f hc hp, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
    ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- A finite bound after a positive rescaling gives an actual finite bound
before rescaling; no original norm finiteness premise is needed. -/
theorem eLpNorm_restrict_bound_of_rescaled_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (f : α → ℝ) {c p N : ℝ}
    (hc : 0 < c) (hp : 0 < p)
    (hbound : eLpNorm f (ENNReal.ofReal p)
      ((ENNReal.ofReal c • μ).restrict S) ≤ ENNReal.ofReal N) :
    eLpNorm f (ENNReal.ofReal p) (μ.restrict S) ≤
      ENNReal.ofReal (c ^ (-(1 / p)) * N) := by
  calc
    _ = ENNReal.ofReal (c ^ (-(1 / p))) *
        eLpNorm f (ENNReal.ofReal p) ((ENNReal.ofReal c • μ).restrict S) :=
      eLpNorm_restrict_eq_rescaled_norm μ S f hc hp
    _ ≤ ENNReal.ofReal (c ^ (-(1 / p))) * ENNReal.ofReal N := by gcongr
    _ = _ := (ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)).symm

end MathLeanDirichletHeatKernelBounds.Internal.Interior
