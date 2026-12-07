/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SobolevLevelSets

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.SobolevLevelSets

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Each dyadic superlevel is either null, or has positive finite volume and
satisfies the complement interaction estimate at every center. -/
theorem dyadic_superlevel_interaction {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (v : Space d → ℝ)
    (hvmeas : Measurable v) (hvL2 : MemLp v 2 volume) (k : ℤ) :
    let A : Set (Space d) := {y | (2 : ℝ) ^ k < |v y|}
    (volume : Measure (Space d)) A = 0 ∨
      (0 < (volume : Measure (Space d)) A ∧
       (volume : Measure (Space d)) A < ∞ ∧
       ∀ x : Space d,
         ENNReal.ofReal (complementInteractionConstant d s *
           ((volume : Measure (Space d)).real A) ^ (-2 * s / (d : ℝ))) ≤
           ∫⁻ y : Space d in Aᶜ,
             ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s))) := by
  dsimp
  let A : Set (Space d) := {y | (2 : ℝ) ^ k < |v y|}
  have hmeas : MeasurableSet A := measurableSet_abs_superlevel hvmeas _
  have hfin : (volume : Measure (Space d)) A < ∞ :=
    measure_abs_superlevel_lt_top hvL2 (by positivity)
  by_cases hz : (volume : Measure (Space d)) A = 0
  · exact Or.inl hz
  · right
    have hpos : 0 < (volume : Measure (Space d)) A := pos_iff_ne_zero.mpr hz
    exact ⟨hpos, hfin, fun x => complement_interaction_lower_bound hd hs hmeas hpos hfin x⟩

end MathLeanDirichletHeatKernelBounds.Internal.SobolevLevelSets
