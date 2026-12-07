/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Testing a fixed L¹ Hilbert forcing against uniformly convergent paths. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-- Uniform convergence on the integration set passes a fixed L¹ Hilbert
forcing term. Only the limiting path needs a supplied essential bound. -/
theorem l1_inner_tendsto_of_tendstoUniformlyOn
    {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : Measure α) {S : Set α} (hS : MeasurableSet S)
    (k : α → H) (hk : Integrable k (μ.restrict S))
    (v : ℕ → α → H) (u : α → H)
    (hv : ∀ n, AEStronglyMeasurable (v n) (μ.restrict S))
    (M : ℝ) (hM : ∀ᵐ t ∂μ.restrict S, ‖u t‖ ≤ M)
    (hlim : TendstoUniformlyOn v u atTop S) :
    Tendsto (fun n => ∫ t in S, ⟪k t, v n t⟫_ℝ ∂μ) atTop
      (𝓝 (∫ t in S, ⟪k t, u t⟫_ℝ ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖k t‖ * (M + 1))
  · exact Eventually.of_forall fun n => hk.aestronglyMeasurable.inner (hv n)
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem hS, hM] with t ht hMt
    have hdist : ‖v n t - u t‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact hn t ht
    have hvn : ‖v n t‖ ≤ M + 1 := by
      have hnrm := norm_le_norm_sub_add (v n t) (u t)
      linarith
    exact (norm_inner_le_norm (k t) (v n t)).trans
      (mul_le_mul_of_nonneg_left hvn (norm_nonneg _))
  · exact hk.norm.mul_const (M + 1)
  · filter_upwards [ae_restrict_mem hS] with t ht
    exact tendsto_const_nhds.inner (hlim.tendsto_at ht)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
