/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted logarithmic integrability

Analytic input for the logarithmic test in Kassmann--Weidner (2022), Lemma MSgen2.
The density is the actual cutoff square; the cutoff may vanish.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The cutoff-weighted logarithm is bounded by an affine function of the nonnegative input. -/
theorem weighted_log_scalar_bound {a t ε : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    |t * Real.log ((a + ε) / t)| ≤ |Real.log ε| + a / ε + 1 := by
  by_cases ht0 : t = 0
  · simp only [ht0, zero_mul, abs_zero]
    positivity
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hratio_nonneg : 0 ≤ a / ε := div_nonneg ha hε.le
  have hlog_nonneg : 0 ≤ Real.log (1 + a / ε) :=
    Real.log_nonneg (by linarith)
  have hlog_bound : Real.log (1 + a / ε) ≤ a / ε := by
    calc
      Real.log (1 + a / ε) ≤ (1 + a / ε) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      _ = a / ε := by ring
  have hprod : a + ε = ε * (1 + a / ε) := by
    field_simp [hε.ne']
    ring
  have hlog_id : Real.log ((a + ε) / t) =
      Real.log ε + Real.log (1 + a / ε) - Real.log t := by
    rw [Real.log_div (by positivity) ht0, hprod,
      Real.log_mul hε.ne' (by positivity)]
  have habs_sum :
      |Real.log ε + Real.log (1 + a / ε) - Real.log t| ≤
        |Real.log ε| + |Real.log (1 + a / ε)| + |Real.log t| := by
    calc
      |Real.log ε + Real.log (1 + a / ε) - Real.log t| =
          |(Real.log ε + Real.log (1 + a / ε)) + -Real.log t| := by
            congr 1
      _ ≤ |Real.log ε + Real.log (1 + a / ε)| + |-Real.log t| := abs_add_le _ _
      _ ≤ (|Real.log ε| + |Real.log (1 + a / ε)|) + |Real.log t| := by
        exact add_le_add (abs_add_le _ _) (by rw [abs_neg])
      _ = |Real.log ε| + |Real.log (1 + a / ε)| + |Real.log t| := by ring
  have hfirst : t * |Real.log ε| ≤ |Real.log ε| := by
    calc
      t * |Real.log ε| ≤ 1 * |Real.log ε| :=
        mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
      _ = |Real.log ε| := by ring
  have hsecond : t * |Real.log (1 + a / ε)| ≤ a / ε := by
    rw [abs_of_nonneg hlog_nonneg]
    calc
      t * Real.log (1 + a / ε) ≤ 1 * Real.log (1 + a / ε) :=
        mul_le_mul_of_nonneg_right ht1 hlog_nonneg
      _ = Real.log (1 + a / ε) := by ring
      _ ≤ a / ε := hlog_bound
  have hthird : t * |Real.log t| ≤ 1 := by
    have hlog_mul : |t * Real.log t| < 1 := by
      calc
        |t * Real.log t| = |Real.log t * t| := by congr 1; ring
        _ < 1 := Real.abs_log_mul_self_lt t htpos ht1
    calc
      t * |Real.log t| = |t| * |Real.log t| := by rw [abs_of_nonneg ht]
      _ = |t * Real.log t| := (abs_mul _ _).symm
      _ ≤ 1 := le_of_lt hlog_mul
  calc
    |t * Real.log ((a + ε) / t)| = t * |Real.log ((a + ε) / t)| := by
      rw [abs_mul, abs_of_nonneg ht]
    _ = t * |Real.log ε + Real.log (1 + a / ε) - Real.log t| := by rw [hlog_id]
    _ ≤ t * (|Real.log ε| + |Real.log (1 + a / ε)| + |Real.log t|) :=
      mul_le_mul_of_nonneg_left habs_sum ht
    _ = t * |Real.log ε| + t * |Real.log (1 + a / ε)| + t * |Real.log t| := by ring
    _ ≤ |Real.log ε| + a / ε + 1 := add_le_add (add_le_add hfirst hsecond) hthird

/--
If `u` is nonnegative and square integrable on a finite measure space, then the logarithm
`log ((u + ε) / τ)` is square integrable for the measure with density `τ²`, even when `τ`
vanishes. No positive lower bound on `τ` is required.
-/
theorem memLp_log_div_weightedDensity
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {u τ : α → ℝ} (hu_meas : Measurable u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_mem : MemLp u 2 ν) (hτ_meas : Measurable τ)
    (hτ_nonneg : ∀ x, 0 ≤ τ x) (hτ_le_one : ∀ x, τ x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x => Real.log ((u x + ε) / τ x)) 2
      (ν.withDensity fun x => ENNReal.ofReal ((τ x) ^ 2)) := by
  let L : α → ℝ := fun x => Real.log ((u x + ε) / τ x)
  let W : α → ℝ := fun x => τ x * L x
  let C : ℝ := |Real.log ε| + 1
  let G : α → ℝ := fun x => C + u x / ε
  let d : α → ℝ≥0∞ := fun x => ENNReal.ofReal ((τ x) ^ 2)
  let μ : Measure α := ν.withDensity d
  have hL_meas : Measurable L := by
    dsimp [L]
    exact Real.measurable_log.comp ((hu_meas.add measurable_const).div hτ_meas)
  have hW_meas : Measurable W := by
    dsimp [W]
    exact hτ_meas.mul hL_meas
  have hG_mem : MemLp G 2 ν := by
    have hu_div : MemLp (fun x => u x / ε) 2 ν := by
      simpa [div_eq_mul_inv] using hu_mem.mul_const ε⁻¹
    dsimp [G, C]
    exact (memLp_const (|Real.log ε| + 1)).add hu_div
  have hW_bound : ∀ x, ‖W x‖ ≤ G x := by
    intro x
    have hscalar := weighted_log_scalar_bound (a := u x) (t := τ x) (ε := ε)
      (hu_nonneg x) (hτ_nonneg x) (hτ_le_one x) hε
    have hG_value : G x = |Real.log ε| + u x / ε + 1 := by
      dsimp [G, C]
      ring
    rw [Real.norm_eq_abs]
    change |τ x * Real.log ((u x + ε) / τ x)| ≤ G x
    rw [hG_value]
    exact hscalar
  have hW_mem : MemLp W 2 ν :=
    hG_mem.mono' hW_meas.aestronglyMeasurable (Filter.Eventually.of_forall hW_bound)
  have hd_meas : Measurable d := by
    dsimp [d]
    exact ENNReal.measurable_ofReal.comp (hτ_meas.pow_const 2)
  have hd_finite : ∀ᵐ x ∂ν, d x < ∞ := by
    filter_upwards [] with x
    dsimp [d]
    exact ENNReal.ofReal_lt_top
  have hL_mem : MemLp L 2 μ := by
    change MemLp L 2 (ν.withDensity d)
    rw [memLp_two_iff_integrable_sq hL_meas.aestronglyMeasurable]
    rw [integrable_withDensity_iff_integrable_smul' hd_meas hd_finite]
    have hW_sq : Integrable (fun x => (τ x * L x) ^ 2) ν := hW_mem.integrable_sq
    have hsq_eq :
        (fun x => (d x).toReal • L x ^ 2) = fun x => (τ x * L x) ^ 2 := by
      funext x
      simp only [d, ENNReal.toReal_ofReal (sq_nonneg (τ x)), smul_eq_mul]
      ring
    rw [hsq_eq]
    exact hW_sq
  change MemLp L 2 μ
  exact hL_mem

end MathLeanDirichletHeatKernelBounds.Internal
