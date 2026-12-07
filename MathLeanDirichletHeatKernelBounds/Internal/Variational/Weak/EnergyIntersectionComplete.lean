/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Closedness and completeness of the compatible `L²(V) × L∞(H)` energy space. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Compatibility of the two Bochner classes is closed in the product maximum norm. -/
theorem energyIntersection_isClosed
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) :
    IsClosed (energyIntersection Q I : Set
      (Lp V 2 (volume.restrict I) × Lp H ∞ (volume.restrict I))) := by
  let μ : Measure ℝ := volume.restrict I
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨by simp⟩
  apply IsSeqClosed.isClosed
  intro u x hu hx
  have huV : Tendsto (fun n => (u n).1) atTop (𝓝 x.1) :=
    (continuous_fst.tendsto x).comp hx
  have huH : Tendsto (fun n => (u n).2) atTop (𝓝 x.2) :=
    (continuous_snd.tendsto x).comp hx
  let qLp : Lp V 2 μ →L[ℝ] Lp H 2 μ := Q.compLpL 2 μ
  have hqLp : Tendsto (fun n => qLp (u n).1) atTop (𝓝 (qLp x.1)) :=
    (qLp.continuous.tendsto x.1).comp huV
  have hqMeasure : TendstoInMeasure μ (fun n => qLp (u n).1) atTop (qLp x.1) :=
    tendstoInMeasure_of_tendsto_Lp hqLp
  have hHMeasure : TendstoInMeasure μ (fun n => (u n).2) atTop (x.2) :=
    tendstoInMeasure_of_tendsto_Lp huH
  have hcompat (n : ℕ) :
      qLp (u n).1 =ᵐ[μ] (fun t => (u n).2 t) := by
    have hfirst := Q.coeFn_compLpL (p := 2) (μ := μ) (u n).1
    have hsecond : ∀ᵐ t ∂μ, Q ((u n).1 t) = (u n).2 t := by
      have hu_n := hu n
      change ∀ᵐ t ∂μ, Q ((u n).1 t) = (u n).2 t at hu_n
      exact hu_n
    filter_upwards [hfirst, hsecond] with t hfirst hsecond
    exact hfirst.trans hsecond
  have hlimitQ : qLp x.1 =ᵐ[μ] (fun t => Q (x.1 t)) := by
    exact Q.coeFn_compLpL (p := 2) (μ := μ) x.1
  have hqMeasure' :
      TendstoInMeasure μ (fun n => qLp (u n).1) atTop (fun t => Q (x.1 t)) :=
    hqMeasure.congr_right hlimitQ
  have hHMeasure' :
      TendstoInMeasure μ (fun n => qLp (u n).1) atTop (fun t => x.2 t) :=
    hHMeasure.congr_left (fun n => (hcompat n).symm)
  change ∀ᵐ t ∂μ, Q (x.1 t) = x.2 t
  exact tendstoInMeasure_ae_unique hqMeasure' hHMeasure'

/-- Completeness of compatible energy paths when both spatial spaces are complete. -/
instance energyIntersectionCompleteSpace
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) : CompleteSpace (EnergyIntersection Q I) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨by simp⟩
  exact (energyIntersection_isClosed Q I).completeSpace_coe

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
