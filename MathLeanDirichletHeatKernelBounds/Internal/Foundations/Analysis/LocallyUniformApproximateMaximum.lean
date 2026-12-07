/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! A compactness lemma for approximate maxima on expanding balls. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter
open scoped Topology

/-- Locally uniform convergence turns approximate maxima on expanding balls into
a global maximum of the limit along the subsequence selected by compactness. -/
theorem exists_strictMono_subseq_tendsto_global_maximum_of_locally_uniform_approximate_maxima
    {d : ℕ} (S : Set (Space d)) (hS : IsCompact S)
    (f : ℕ → Space d → ℝ) (v : Space d → ℝ) (hv : Continuous v)
    (hlocal : TendstoLocallyUniformly f v atTop)
    (z : ℕ → Space d) (hz : ∀ n, z n ∈ S)
    (c : ℝ) (hc : ∀ n, c ≤ f n (z n))
    (R ε : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ n x, ‖x‖ < R n →
      f n x ≤ (1 + ε n) * f n (z n)) :
    ∃ σ : ℕ → ℕ, ∃ zInf : Space d, StrictMono σ ∧ zInf ∈ S ∧
      Tendsto (fun n => z (σ n)) atTop (𝓝 zInf) ∧
      Tendsto (fun n => f (σ n) (z (σ n))) atTop (𝓝 (v zInf)) ∧
      c ≤ v zInf ∧ ∀ x : Space d, v x ≤ v zInf := by
  obtain ⟨zInf, hzInf, σ, hσ, hzσ⟩ := hS.tendsto_subseq (x := z) hz
  have hzLimit : Tendsto (fun n => z (σ n)) atTop (𝓝 zInf) := by
    simpa only [Function.comp_def] using hzσ
  have hUniformS : TendstoUniformlyOn f v atTop S :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hlocal) S hS
  have hUniformSσ :
      TendstoUniformlyOn (fun n => f (σ n)) v atTop S := by
    intro V hV
    exact hσ.tendsto_atTop.eventually (hUniformS V hV)
  have hUniform :
      TendstoUniformly (fun n (x : S) => f (σ n) x)
        (fun x : S => v x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards
      [(Metric.tendstoUniformlyOn_iff.mp hUniformSσ) δ hδ] with n hn
    intro x
    exact hn (x : Space d) x.property
  have hzSubtype :
      Tendsto (fun n : ℕ => (⟨z (σ n), hz (σ n)⟩ : S)) atTop
        (𝓝 (⟨zInf, hzInf⟩ : S)) := by
    apply tendsto_subtype_rng.mpr
    exact hzLimit
  have hMovingValue :
      Tendsto (fun n : ℕ => f (σ n) (z (σ n))) atTop
        (𝓝 (v zInf)) := by
    exact hUniform.tendsto_comp
      ((hv.comp continuous_subtypeVal).continuousAt) hzSubtype
  have hRσ : Tendsto (fun n => R (σ n)) atTop atTop :=
    hR.comp hσ.tendsto_atTop
  have hεσ : Tendsto (fun n => ε (σ n)) atTop (𝓝 0) :=
    hε.comp hσ.tendsto_atTop
  have hFactor :
      Tendsto (fun n => 1 + ε (σ n)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hεσ
  have hProduct :
      Tendsto (fun n => (1 + ε (σ n)) * f (σ n) (z (σ n))) atTop
        (𝓝 (v zInf)) := by
    simpa only [one_mul] using hFactor.mul hMovingValue
  have hLowerEventually :
      ∀ᶠ n in atTop, c ≤ f (σ n) (z (σ n)) :=
    Eventually.of_forall fun n => hc (σ n)
  have hcLimit : c ≤ v zInf :=
    le_of_tendsto_of_tendsto
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c))
      hMovingValue hLowerEventually
  have hGlobal : ∀ x : Space d, v x ≤ v zInf := by
    intro x
    have hApproxEventually :
        ∀ᶠ n in atTop,
          f (σ n) x ≤ (1 + ε (σ n)) * f (σ n) (z (σ n)) := by
      filter_upwards [hRσ.eventually_gt_atTop ‖x‖] with n hn
      exact happrox (σ n) x hn
    exact le_of_tendsto_of_tendsto
      ((hlocal.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ x)).comp hσ.tendsto_atTop)
      hProduct hApproxEventually
  exact ⟨σ, zInf, hσ, hzInf, hzLimit, hMovingValue, hcLimit, hGlobal⟩

end MathLeanDirichletHeatKernelBounds.Internal
