/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A continuous fixed-middle-time density from operator-norm point evaluations
and the adjoint evolution pairing. The ambient row is extended by zero off the
open domain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory
open scoped InnerProductSpace

/-- The scalar obtained by pairing two real Hilbert point evaluations. -/
noncomputable def kernelEvaluationPairing {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (e f : H →L[ℝ] ℝ) : ℝ :=
  f ((InnerProductSpace.toDual ℝ H).symm e)

theorem kernelEvaluationPairing_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (e f : H →L[ℝ] ℝ) :
    kernelEvaluationPairing e f = kernelEvaluationPairing f e := by
  let u := (InnerProductSpace.toDual ℝ H).symm e
  let v := (InnerProductSpace.toDual ℝ H).symm f
  change f u = e v
  calc
    f u = ⟪v, u⟫_ℝ := (InnerProductSpace.toDual_symm_apply (x := u) (y := f)).symm
    _ = ⟪u, v⟫_ℝ := real_inner_comm _ _
    _ = e v := InnerProductSpace.toDual_symm_apply (x := v) (y := e)

open Classical in
/-- A continuous family of later point evaluations, composed with an early
evolution, has one jointly continuous density on `Γ × Ω`. The density row is
extended literally by zero to the ambient space. Its `L²` representative is
the reversed evolution applied to the Riesz vector of the evaluation, so the
row pairs absolutely integrably with every `L²` datum. -/
theorem continuous_kernel_composition_density_and_columns_exists
    {d : ℕ} {Γ : Type*} [TopologicalSpace Γ]
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    ∀ (F : Γ → H →L[ℝ] ℝ), Continuous F →
      ∀ (A B : H →L[ℝ] H),
        (∀ g h, ⟪g, A h⟫_ℝ = ⟪B g, h⟫_ℝ) →
        ∀ (D : Ω → H →L[ℝ] ℝ), Continuous D →
          (∀ g, ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, D ⟨y, hy⟩ g = (B g) y) →
          ∃ p : Γ × Ω → ℝ, Continuous p ∧
            (∀ y : Ω, ∃ f : H, ∀ γ, p (γ, y) = F γ f) ∧
            (∀ γ y, |p (γ, y)| ≤ ‖F γ‖ * ‖D y‖) ∧
            (∀ γ y, p (γ, y) = kernelEvaluationPairing (F γ) (D y)) ∧
            (let row : Γ → Space d → ℝ := fun γ y =>
              if hy : y ∈ Ω then p (γ, ⟨y, hy⟩) else 0;
             ∀ γ, MemLp (row γ) 2 μ ∧
               ∀ f : H, Integrable (fun y => row γ y * f y) μ ∧
                 F γ (A f) = ∫ y, row γ y * f y ∂μ) := by
  intro μ H F hF A B hAdj D hD hEval
  let r : Γ → H := fun γ => (InnerProductSpace.toDual ℝ H).symm (F γ)
  have hr : Continuous r := by
    dsimp [r]
    exact ((InnerProductSpace.toDual ℝ H).symm).continuous.comp hF
  let p : Γ × Ω → ℝ := fun z => D z.2 (r z.1)
  have hp : Continuous p := by
    change Continuous (fun z : Γ × Ω => D z.2 (r z.1))
    exact Continuous.clm_apply (hD.comp continuous_snd) (hr.comp continuous_fst)
  let row : Γ → Space d → ℝ := fun γ y =>
    if hy : y ∈ Ω then p (γ, ⟨y, hy⟩) else 0
  have hRowAE (γ : Γ) : row γ =ᵐ[μ] (fun y => (B (r γ)) y) := by
    filter_upwards [hEval (r γ), ae_restrict_mem hΩ.measurableSet] with y hyEval hyΩ
    simp only [row, p, dite_eq_left hyΩ]
    exact hyEval hyΩ
  have hColumns (y : Ω) : ∃ f : H, ∀ γ, p (γ, y) = F γ f := by
    let f : H := (InnerProductSpace.toDual ℝ H).symm (D y)
    refine ⟨f, fun γ => ?_⟩
    change D y (r γ) = F γ f
    calc
      D y (r γ) = ⟪f, r γ⟫_ℝ := (InnerProductSpace.toDual_symm_apply
        (x := r γ) (y := D y)).symm
      _ = ⟪r γ, f⟫_ℝ := real_inner_comm _ _
      _ = F γ f := InnerProductSpace.toDual_symm_apply (x := f) (y := F γ)
  have hBound (γ : Γ) (y : Ω) : |p (γ, y)| ≤ ‖F γ‖ * ‖D y‖ := by
    rw [mul_comm]
    calc
      |p (γ, y)| = ‖D y (r γ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖D y‖ * ‖r γ‖ := (D y).le_opNorm (r γ)
      _ = ‖D y‖ * ‖F γ‖ := by rw [LinearIsometryEquiv.norm_map]
  refine ⟨p, hp, hColumns, hBound, fun _ _ => rfl, ?_⟩
  change ∀ γ, MemLp (row γ) 2 μ ∧
    ∀ f : H, Integrable (fun y => row γ y * f y) μ ∧
      F γ (A f) = ∫ y, row γ y * f y ∂μ
  intro γ
  refine ⟨MemLp.ae_eq (hRowAE γ).symm (Lp.memLp (B (r γ))), ?_⟩
  intro f
  have hPairAE :
      (fun y => ⟪(B (r γ)) y, f y⟫_ℝ) =ᵐ[μ]
        (fun y => row γ y * f y) := by
    filter_upwards [hRowAE γ] with y hy
    rw [Real.inner_apply, ← hy, mul_comm]
  refine ⟨(L2.integrable_inner (B (r γ)) f).congr hPairAE, ?_⟩
  calc
    F γ (A f) = ⟪r γ, A f⟫_ℝ :=
      (InnerProductSpace.toDual_symm_apply (x := A f) (y := F γ)).symm
    _ = ⟪B (r γ), f⟫_ℝ := hAdj (r γ) f
    _ = ∫ y, row γ y * f y ∂μ := by
      rw [L2.inner_def]
      exact integral_congr_ae hPairAE

open Classical in
/-- The continuous composition density represents every L² datum. -/
theorem continuous_kernel_composition_density_exists
    {d : ℕ} {Γ : Type*} [TopologicalSpace Γ]
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    ∀ (F : Γ → H →L[ℝ] ℝ), Continuous F →
      ∀ (A B : H →L[ℝ] H),
        (∀ g h, ⟪g, A h⟫_ℝ = ⟪B g, h⟫_ℝ) →
        ∀ (D : Ω → H →L[ℝ] ℝ), Continuous D →
          (∀ g, ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, D ⟨y, hy⟩ g = (B g) y) →
          ∃ p : Γ × Ω → ℝ, Continuous p ∧
            (let row : Γ → Space d → ℝ := fun γ y =>
              if hy : y ∈ Ω then p (γ, ⟨y, hy⟩) else 0;
             ∀ γ, MemLp (row γ) 2 μ ∧
               ∀ f : H, Integrable (fun y => row γ y * f y) μ ∧
                 F γ (A f) = ∫ y, row γ y * f y ∂μ) := by
  intro μ H F hF A B hAdj D hD hEval
  obtain ⟨p, hp, _, _, _, hRows⟩ :=
    continuous_kernel_composition_density_and_columns_exists Ω hΩ F hF A B hAdj D hD hEval
  exact ⟨p, hp, hRows⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
