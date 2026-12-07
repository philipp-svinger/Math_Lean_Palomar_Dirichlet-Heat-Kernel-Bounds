/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousKernelComposition
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.PositiveL2EvaluationDensity
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation

/-! Uniqueness and positivity of the continuous L² rows. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped InnerProductSpace

/-- The full collection of L² data determines a row as an almost-everywhere
class. -/
theorem kernel_row_ae_eq_of_integrals_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ v : Lp ℝ 2 μ, (∫ x, f x * v x ∂μ) = ∫ x, g x * v x ∂μ) :
    f =ᵐ[μ] g := by
  let H := Lp ℝ 2 μ
  have hInner (u : X → ℝ) (hu : MemLp u 2 μ) (v : H) :
      ⟪hu.toLp u, v⟫_ℝ = ∫ x, u x * v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, mul_comm]
  have hLp : hf.toLp f = hg.toLp g := by
    apply (InnerProductSpace.toDual ℝ H).injective
    apply ContinuousLinearMap.ext
    intro v
    change ⟪hf.toLp f, v⟫_ℝ = ⟪hg.toLp g, v⟫_ℝ
    rw [hInner f hf v, hInner g hg v]
    exact h v
  exact hf.coeFn_toLp.symm.trans (hLp ▸ hg.coeFn_toLp)

/-- Positivity of the represented functional gives a pointwise nonnegative
row on the open domain whenever that row is continuous there. -/
theorem continuous_kernel_row_nonnegative
    {d : ℕ} (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict Ω))
    (hCont : ContinuousOn f Ω)
    (h : ∀ g : Lp ℝ 2 (volume.restrict Ω), (∀ᵐ x ∂volume.restrict Ω, 0 ≤ g x) →
      0 ≤ ∫ x in Ω, f x * g x) : ∀ x ∈ Ω, 0 ≤ f x := by
  let μ := (volume : Measure (Space d)).restrict Ω
  let H := Lp ℝ 2 μ
  let ev : H →L[ℝ] ℝ := InnerProductSpace.toDual ℝ H (hf.toLp f)
  have hEv (g : H) : ev g = ∫ x, f x * g x ∂μ := by
    change ⟪hf.toLp f, g⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, mul_comm]
  obtain ⟨k, _, hkPos, hk, _, hK⟩ := positive_l2_evaluation_density_exists μ ev
    (fun g hg => (h g hg).trans_eq (hEv g).symm)
  have hEq : f =ᵐ[μ] k := kernel_row_ae_eq_of_integrals_eq hf hk
    (fun g => (hEv g).symm.trans (hK g).2)
  have hPos : ∀ᵐ x ∂μ, 0 ≤ f x := hEq.mono fun x hx => (hkPos x).trans_eq hx.symm
  exact leOn_of_ae_le_continuousOn volume hΩ continuousOn_const hCont hPos

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
