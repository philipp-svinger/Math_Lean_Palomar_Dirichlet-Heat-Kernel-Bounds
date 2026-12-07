/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.ContinuousOn

/-! Identify an almost-everywhere truncation limit with an actual continuous
subtype limit. The resulting ambient representative retains the exterior data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Filter MeasureTheory
open scoped Topology

/-- Uniform convergence on a containing set identifies the interior values of
an almost-everywhere truncation limit with a continuous representative. -/
theorem exists_continuousOn_representative_of_uniform_truncation_limit
    {d : ℕ} (U K : Set (Space d)) (hUK : U ⊆ K)
    (u : ℕ → Space d → ℝ) (uInf : Space d → ℝ) (w : C(K, ℝ))
    (hae : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => U.indicator (u n) x) atTop (𝓝 (uInf x)))
    (huniform : TendstoUniformly (fun n (x : K) => u n x) w atTop) :
    ∃ v : Space d → ℝ, v =ᵐ[volume] uInf ∧ ContinuousOn v U ∧
      (∀ x (hx : x ∈ U), v x = w ⟨x, hUK hx⟩) ∧
      ∀ x ∉ U, v x = uInf x := by
  classical
  let v : Space d → ℝ := fun x =>
    if hx : x ∈ U then w ⟨x, hUK hx⟩ else uInf x
  have hvalue (x : Space d) (hx : x ∈ U) : v x = w ⟨x, hUK hx⟩ := by
    simp only [v, dite_eq_left hx]
  have heq : v =ᵐ[volume] uInf := by
    filter_upwards [hae] with x hx
    by_cases hxU : x ∈ U
    · rw [hvalue x hxU]
      have hpoint : Tendsto (fun n => u n x) atTop (𝓝 (uInf x)) := by
        simpa only [indicator_of_mem hxU] using hx
      exact tendsto_nhds_unique (huniform.tendsto_at ⟨x, hUK hxU⟩) hpoint
    · simp only [v, dite_eq_right hxU]
  have hcont : ContinuousOn v U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hmap : Continuous (fun x : U => (⟨x.val, hUK x.property⟩ : K)) :=
      continuous_subtypeVal.subtype_mk (fun x => hUK x.property)
    have hcomp := w.continuous.comp hmap
    convert hcomp using 1
    funext x
    exact hvalue x.val x.property
  refine ⟨v, heq, hcont, hvalue, ?_⟩
  intro x hx
  simp only [v, dite_eq_right hx]

end MathLeanDirichletHeatKernelBounds.Internal
