/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedWeakLimit

/-! Genuine energy tensors as bounded linear maps of their spatial vector. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter
open scoped ENNReal

namespace EnergyIntersection

/-- Multiply a fixed scalar Lp path by a varying vector as a bounded linear map. -/
def scalarTensorCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure ℝ} (η : Lp ℝ p μ) :
    V →L[ℝ] Lp V p μ :=
  ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).flip.compLpL₂ p μ).flip η

/-- This operator retains the literal scalar-times-vector representative. -/
theorem scalarTensorCLM_ae {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure ℝ}
    (η : ℝ → ℝ) (hη : MemLp η p μ) (v : V) :
    (scalarTensorCLM (hη.toLp η) v : ℝ → V) =ᵐ[μ] fun t => η t • v := by
  have h := ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).flip v).coeFn_compLp
    (hη.toLp η)
  filter_upwards [h, hη.coeFn_toLp] with t ht hηt
  simpa only [scalarTensorCLM, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compLpL₂_apply_apply, ContinuousLinearMap.lsmul_apply, hηt] using ht

/-- The actual tensor path depends bounded-linearly on the spatial vector. -/
def tensorPathCLM {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (η : ℝ → ℝ)
    (hη₂ : MemLp η 2 (volume.restrict I))
    (hηTop : MemLp η ∞ (volume.restrict I)) : V →L[ℝ] EnergyIntersection Q I := by
  let A : V →L[ℝ] Lp V 2 (volume.restrict I) := scalarTensorCLM (hη₂.toLp η)
  let B : V →L[ℝ] Lp H ∞ (volume.restrict I) :=
    (scalarTensorCLM (hηTop.toLp η)).comp Q
  apply (A.prod B).codRestrict (energyIntersection Q I)
  intro v
  change ∀ᵐ t ∂volume.restrict I, Q (A v t) = B v t
  filter_upwards [scalarTensorCLM_ae η hη₂ v, scalarTensorCLM_ae η hηTop (Q v)]
    with t ht hs
  change Q (scalarTensorCLM (hη₂.toLp η) v t) =
    scalarTensorCLM (hηTop.toLp η) (Q v) t
  rw [ht, hs, map_smul]

/-- The operator evaluates to the pre-existing literal compatible tensor. -/
theorem tensorPathCLM_apply {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (η : ℝ → ℝ)
    (hη₂ : MemLp η 2 (volume.restrict I))
    (hηTop : MemLp η ∞ (volume.restrict I)) (v : V) :
    tensorPathCLM Q I η hη₂ hηTop v = tensorPath Q I η hη₂ hηTop v := by
  apply Subtype.ext
  apply Prod.ext
  · apply Lp.ext
    exact (scalarTensorCLM_ae η hη₂ v).trans
      (tensorPath_fst_ae Q I η hη₂ hηTop v).symm
  · apply Lp.ext
    have hright : ((tensorPath Q I η hη₂ hηTop v).val.2 : ℝ → H) =ᵐ[volume.restrict I]
        fun t => η t • Q v :=
      (hηTop.smul (memLp_top_const (Q v))).coeFn_toLp
    exact (scalarTensorCLM_ae η hηTop (Q v)).trans hright.symm

/-- Compact continuous scalar tests define the corresponding bounded tensor
operator without imposing spatial smoothness. -/
def smoothTensorCLM {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (η : ℝ → ℝ)
    (hη : Continuous η) (hc : HasCompactSupport η) : V →L[ℝ] EnergyIntersection Q I :=
  tensorPathCLM Q I η
    ((hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self)
    (hη.memLp_top_of_hasCompactSupport hc (volume.restrict I))

/-- This bounded operator preserves the exact smooth tensor used by weak
source functionals, including both actual time-path components. -/
theorem smoothTensorCLM_apply {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (η : ℝ → ℝ)
    (hη : Continuous η) (hc : HasCompactSupport η) (v : V) :
    smoothTensorCLM Q I η hη hc v = smoothTensor Q I η hη hc v :=
  tensorPathCLM_apply Q I η _ _ v

end EnergyIntersection
end MathLeanDirichletHeatKernelBounds.Internal.Variational
