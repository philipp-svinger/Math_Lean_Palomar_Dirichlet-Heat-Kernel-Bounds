/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integration of a nonnegative kernel over finitely many overlapping time strips. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set
open scoped ENNReal

/-- Bounds for a positive integral on a finite covering family add, even when
the strips overlap. Integrability transfers to the covered set. -/
theorem positive_integral_le_sum_of_finite_cover {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] (μ : Measure X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    {T : Set X} (A : ι → Set X) (hcover : T ⊆ ⋃ i, A i)
    (H : ι → ℝ) (hA : ∀ i, IntegrableOn f (A i) μ ∧ (∫ x in A i, f x ∂μ) ≤ H i) :
    IntegrableOn f T μ ∧ (∫ x in T, f x ∂μ) ≤ ∑ i, H i := by
  have hT := (integrableOn_finite_iUnion.mpr fun i => (hA i).1).mono_set hcover
  have hH (i : ι) : 0 ≤ H i := (integral_nonneg hf).trans (hA i).2
  refine ⟨hT, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => hH i)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hT (Filter.Eventually.of_forall hf),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hH i)]
  apply (lintegral_mono_set hcover).trans
  apply (lintegral_iUnion_le A (fun x => ENNReal.ofReal (f x))).trans
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  rw [← ofReal_integral_eq_lintegral_ofReal (hA i).1 (Filter.Eventually.of_forall hf)]
  exact ENNReal.ofReal_le_ofReal (hA i).2

/-- In the positive tail mean the time length and the radius power cancel,
leaving a scale-independent coefficient on the ordinary integral. -/
theorem positive_tail_strip_remove_time_mean {m r I H : ℝ} (hr : 0 < r)
    (hb : ((r / 8) ^ m * I) / ((3 / 8 : ℝ) * r ^ m) ≤ H) :
    I ≤ ((3 / 8 : ℝ) * (8 : ℝ) ^ m) * H := by
  have hrm := Real.rpow_pos_of_pos hr m
  have h8 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) m
  have he : ((r / 8) ^ m * I) / ((3 / 8 : ℝ) * r ^ m) =
      I / ((3 / 8 : ℝ) * (8 : ℝ) ^ m) := by
    rw [Real.div_rpow hr.le (by norm_num)]
    field_simp [hrm.ne', h8.ne']
  rw [he] at hb
  exact ((div_le_iff₀ (mul_pos (by norm_num) h8)).mp hb).trans_eq (mul_comm _ _)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
