/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel

/-! The ambient density of a Dirichlet transition vanishes in each exterior coordinate. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
open MeasureTheory Set
variable {d : ℕ} {Ω : Set (Space d)}
  {P Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}

/-- Extend both spatial coordinates of the transition density by zero. -/
noncomputable def ambientDensity (k : ContinuousEndpointKernel Ω P Q) (x y : Space d) : ℝ :=
  kernelSectionZero (fun w : Ω => k.row w y) x

theorem ambientDensity_row (k : ContinuousEndpointKernel Ω P Q)
    {x : Space d} (hx : x ∈ Ω) (y : Space d) :
    k.ambientDensity x y = k.row ⟨x,hx⟩ y := kernelSectionZero_of_mem _ hx

theorem ambientDensity_of_mem (k : ContinuousEndpointKernel Ω P Q)
    {x y : Space d} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    k.ambientDensity x y = k.density (⟨x,hx⟩,⟨y,hy⟩) :=
  (k.ambientDensity_row hx y).trans (kernelSectionZero_of_mem _ hy)

theorem ambientDensity_eq_zero (k : ContinuousEndpointKernel Ω P Q)
    {x y : Space d} (h : x ∉ Ω ∨ y ∉ Ω) : k.ambientDensity x y = 0 := by
  classical
  by_cases hx : x ∈ Ω
  · rw [k.ambientDensity_row hx, row, kernelSectionZero, dite_eq_right (h.resolve_left
      (not_not.mpr hx))]
  · exact dite_eq_right hx

theorem ambientDensity_column (k : ContinuousEndpointKernel Ω P Q)
    (x : Space d) {y : Space d} (hy : y ∈ Ω) :
    k.ambientDensity x y = k.column ⟨y,hy⟩ x := by
  classical
  by_cases hx : x ∈ Ω
  · exact (k.ambientDensity_of_mem hx hy).trans (kernelSectionZero_of_mem (fun z : Ω =>
      k.density (z,⟨y,hy⟩)) hx).symm
  · rw [k.ambientDensity_eq_zero (Or.inl hx), column, kernelSectionZero, dite_eq_right hx]

theorem ambientDensity_nonneg (k : ContinuousEndpointKernel Ω P Q) (x y : Space d) :
    0 ≤ k.ambientDensity x y := by
  by_cases hx : x ∈ Ω
  · by_cases hy : y ∈ Ω
    · rw [k.ambientDensity_of_mem hx hy]
      exact k.nonnegative _
    · rw [k.ambientDensity_eq_zero (Or.inr hy)]
  · rw [k.ambientDensity_eq_zero (Or.inl hx)]

theorem ambientDensity_row_mass_le_one (k : ContinuousEndpointKernel Ω P Q) (x : Space d) :
    (∫ y in Ω, k.ambientDensity x y) ≤ 1 := by
  by_cases hx : x ∈ Ω
  · simp only [k.ambientDensity_row hx]
    exact (k.row_data ⟨x,hx⟩).2.1
  · simp only [fun y => k.ambientDensity_eq_zero (y := y) (Or.inl hx), integral_zero, zero_le_one]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
