/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation

/-! Actual column propagation and spatial transfer from canonical sections
to the continuous endpoint density. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A spatially continuous output inherits an almost-everywhere lower bound
on any open subset of the domain. -/
theorem continuous_endpoint_ge_of_ae_lower
    {d : ℕ} {Ω B : Set (Space d)} (_hΩ : IsOpen Ω) (hB : IsOpen B) (hSub : B ⊆ Ω)
    (F : Ω → ℝ) (hF : Continuous F) (g : Space d → ℝ) (c : ℝ)
    (hEq : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Ω, ∀ hx : x ∈ Ω, F ⟨x, hx⟩ = g x)
    (hLower : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Ω, x ∈ B → c ≤ g x)
    (y : Ω) (hy : y.val ∈ B) : c ≤ F y := by
  let f := kernelSectionZero F
  have hf : ContinuousOn f B := (continuousOn_kernelSectionZero hF).mono hSub
  have hAEF : ∀ᵐ x ∂(volume : Measure (Space d)).restrict B, c ≤ f x := by
    have hBoth := ae_restrict_of_ae_restrict_of_subset hSub (hEq.and hLower)
    filter_upwards [hBoth, ae_restrict_mem hB.measurableSet] with x hx hxB
    change c ≤ kernelSectionZero F x
    rw [kernelSectionZero_of_mem _ (hSub hxB), hx.1 (hSub hxB)]
    exact hx.2 hxB
  have h := leOn_of_ae_le_continuousOn volume hB continuousOn_const hf hAEF y.val hy
  simpa only [f, kernelSectionZero_of_mem _ y.property] using h

/-- The genuine forward evolution of a scaled earlier column is the same
scaled total transition column, by pointwise composition. -/
theorem ContinuousEndpointKernel.forward_scaled_column_ae
    {d : ℕ} {Ω : Set (Space d)} (_hΩ : IsOpen Ω)
    {P₀ Q₀ P₁ Q₁ P₂ Q₂ :
      Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
    (k₀ : ContinuousEndpointKernel Ω P₀ Q₀) (k₁ : ContinuousEndpointKernel Ω P₁ Q₁)
    (k₂ : ContinuousEndpointKernel Ω P₂ Q₂) (y : Ω) (a : ℝ)
    (hComp : ∀ x : Ω, k₂.density (x, y) =
      ∫ z in Ω, k₁.row x z * k₀.column y z)
    (f : Lp ℝ 2 (volume.restrict Ω))
    (hf : (f : Space d → ℝ) =ᵐ[volume.restrict Ω] (fun z => a * k₀.column y z)) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ hx : x ∈ Ω,
      a * k₂.density (⟨x, hx⟩, y) = (P₁ f) x := by
  filter_upwards [k₁.forward_ae f] with x hx hxΩ
  let x' : Ω := ⟨x, hxΩ⟩
  calc
    a * k₂.density (x', y) =
        ∫ z in Ω, a * (k₁.row x' z * k₀.column y z) := by
      rw [hComp x', integral_const_mul]
    _ = ∫ z in Ω, k₁.row x' z * f z := by
      apply integral_congr_ae
      filter_upwards [hf] with z hz
      rw [hz]
      ring
    _ = k₁.forward x' f := (((k₁.row_data x').2.2 f).2).symm
    _ = _ := hx hxΩ

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
