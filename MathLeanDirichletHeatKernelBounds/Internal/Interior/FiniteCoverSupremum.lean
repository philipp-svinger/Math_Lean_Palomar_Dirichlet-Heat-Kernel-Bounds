/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import Mathlib.Order.Filter.Finite

/-! Supremum estimates from finite local covers. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Filter
open scoped ENNReal

/-- A uniform bound on finitely many measurable covering pieces gives the
same essential supremum bound on the covered set. The cardinality is absent
from the bound, and only finitely many AE conditions are intersected. -/
theorem eLpNorm_top_le_of_finite_cover
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (C : Finset ι) (P : ι → Set α) (Q : Set α)
    (hP : ∀ i ∈ C, MeasurableSet (P i)) (hQ : MeasurableSet Q)
    (hcover : Q ⊆ ⋃ i ∈ C, P i)
    (u : α → ℝ) (hu : AEStronglyMeasurable u (μ.restrict Q))
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ i ∈ C, eLpNorm u ∞ (μ.restrict (P i)) ≤ ENNReal.ofReal B) :
    eLpNorm u ∞ (μ.restrict Q) ≤ ENNReal.ofReal B := by
  have hlocal (i : ι) (hi : i ∈ C) :
      ∀ᵐ z ∂μ, z ∈ P i → |u z| ≤ B := by
    have hfinite : eLpNorm u ∞ (μ.restrict (P i)) < ∞ :=
      (hbound i hi).trans_lt ENNReal.ofReal_lt_top
    have hheight : (eLpNorm u ∞ (μ.restrict (P i))).toReal ≤ B := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound i hi)
      simpa only [ENNReal.toReal_ofReal hB] using h
    have hAE := (ae_abs_le_eLpNorm_top_toReal (μ.restrict (P i)) u hfinite).mono
      (fun z hz => hz.trans hheight)
    exact (ae_restrict_iff' (hP i hi)).1 hAE
  have hall : ∀ᵐ z ∂μ, ∀ i ∈ C, z ∈ P i → |u z| ≤ B :=
    (Filter.eventually_all_finset C).2 hlocal
  have hwhole : ∀ᵐ z ∂μ.restrict Q, ‖u z‖ ≤ B := by
    filter_upwards [hall.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hQ] with z hz hzQ
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hcover hzQ)
    simpa only [Real.norm_eq_abs] using hz i hi hzi
  simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using
    (eLpNorm_le_of_ae_bound (p := ∞) hu hwhole)
end MathLeanDirichletHeatKernelBounds.Internal.Interior
