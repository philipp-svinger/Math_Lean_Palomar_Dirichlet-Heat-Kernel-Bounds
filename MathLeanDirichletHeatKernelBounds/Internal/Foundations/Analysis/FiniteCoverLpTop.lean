/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Order.Filter.Finite

/-! A common essential-supremum bound on a finite measurable cover gives the
same bound on the covered set. In particular, covering local PDE estimates
need not introduce a factor depending on the number of cylinders. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Filter
open scoped ENNReal

/-- A uniform L-infinity bound on a finite cover passes to its covered set,
with no multiplicative cover-cardinality factor. Measurability on the covered
set is explicit because `eLpNorm` records its failure as infinity. -/
theorem eLpNorm_top_le_of_finite_cover {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (A : Set α) (hA : MeasurableSet A)
    (F : Finset ι) (U : ι → Set α) (hU : ∀ i ∈ F, MeasurableSet (U i))
    (hcover : A ⊆ ⋃ i ∈ F, U i) (hf : AEStronglyMeasurable f (μ.restrict A))
    (M : ℝ≥0∞) (hbound : ∀ i ∈ F, eLpNorm f ∞ (μ.restrict (U i)) ≤ M) :
    eLpNorm f ∞ (μ.restrict A) ≤ M := by
  have hlocal (i : ι) (hi : i ∈ F) :
      ∀ᵐ x ∂μ.restrict A, x ∈ U i → ‖f x‖ₑ ≤ M := by
    have hnorm : ∀ᵐ x ∂μ.restrict (U i), ‖f x‖ₑ ≤ M :=
      (ae_le_eLpNormEssSup (f := f) (μ := μ.restrict (U i))).mono fun _ hx =>
        hx.trans (eLpNormEssSup_le_eLpNorm_top.trans (hbound i hi))
    exact ((ae_restrict_iff' (hU i hi)).mp hnorm).filter_mono
      (ae_mono Measure.restrict_le_self)
  have hall : ∀ᵐ x ∂μ.restrict A, ∀ i ∈ F, x ∈ U i → ‖f x‖ₑ ≤ M :=
    (eventually_all_finset F).mpr hlocal
  have hglobal : ∀ᵐ x ∂μ.restrict A, ‖f x‖ₑ ≤ M := by
    filter_upwards [hall, ae_restrict_mem hA] with x hx hxA
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hxA)
    exact hx i hi hxi
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_eNorm_bound hglobal

end MathLeanDirichletHeatKernelBounds.Internal
