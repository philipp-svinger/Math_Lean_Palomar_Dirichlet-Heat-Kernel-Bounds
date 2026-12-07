/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergySpaceComplete

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.EnergySpaceComplete

open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- An Hˢ Cauchy sequence converges to the graph element of its given spatial L² limit. -/
theorem cauchy_same_spatial_limit (s : ℝ) (u : ℕ → Hs d s)
    (hc : CauchySeq u)
    (f : Lp ℝ 2 (volume : Measure (Space d)))
    (hf : Tendsto (fun n => Hs.toL2 s (u n)) atTop (𝓝 f)) :
    ∃ v : Hs d s, Tendsto u atTop (𝓝 v) ∧ Hs.toL2 s v = f ∧
      Tendsto (fun n => (fractionalEnergy s Set.univ Set.univ
        (Hs.toL2 s (u n - v) : Space d → ℝ)).toReal) atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, hv, ?_, Hs.tendsto_energy_sub_zero s hv⟩
  exact tendsto_nhds_unique (Hs.tendsto_toL2 s hv) hf

end MathLeanDirichletHeatKernelBounds.Internal.EnergySpaceComplete
