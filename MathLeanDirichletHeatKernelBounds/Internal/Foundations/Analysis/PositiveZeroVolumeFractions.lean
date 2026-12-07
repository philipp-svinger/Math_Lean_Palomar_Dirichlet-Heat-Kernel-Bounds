/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Measure.Real

/-! Positive and zero phases partition a ball for a continuous nonnegative function. -/

@[expose] public section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set
open scoped ENNReal

/-- The positive and zero phase volume fractions sum to one. Only continuity
and nonnegativity on the ball are required. -/
theorem positive_zero_volume_fractions_add
    {d : ℕ} (o : Space d) {r : ℝ} (hr : 0 < r) (u : Space d → ℝ)
    (hcont : ContinuousOn u (ball o r))
    (hnonneg : ∀ x ∈ ball o r, 0 ≤ u x) :
    (volume : Measure (Space d)).real (ball o r ∩ {x | 0 < u x}) /
        (volume : Measure (Space d)).real (ball o r) +
      (volume : Measure (Space d)).real (ball o r ∩ {x | u x = 0}) /
        (volume : Measure (Space d)).real (ball o r) = 1 := by
  let P := ball o r ∩ {x | 0 < u x}
  let Z := ball o r ∩ {x | u x = 0}
  have hP : MeasurableSet P :=
    (hcont.isOpen_inter_preimage isOpen_ball isOpen_Ioi).measurableSet
  have hdisj : Disjoint P Z := by
    apply Set.disjoint_left.mpr
    intro x hxP hxZ
    exact (ne_of_gt hxP.2) hxZ.2
  have hunion : P ∪ Z = ball o r := by
    ext x
    constructor
    · intro hx
      exact hx.elim (fun hp => hp.1) (fun hz => hz.1)
    · intro hx
      by_cases hp : 0 < u x
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, le_antisymm (le_of_not_gt hp) (hnonneg x hx)⟩
  obtain ⟨hpos, hfinite⟩ := ball_volume_pos_finite o hr
  have hPfinite : (volume : Measure (Space d)) P ≠ ⊤ :=
    ((measure_mono (show P ⊆ ball o r from inter_subset_left)).trans_lt hfinite).ne
  have hZfinite : (volume : Measure (Space d)) Z ≠ ⊤ :=
    ((measure_mono (show Z ⊆ ball o r from inter_subset_left)).trans_lt hfinite).ne
  have hsum := measureReal_union' (μ := (volume : Measure (Space d)))
    hdisj hP hPfinite hZfinite
  rw [hunion] at hsum
  have hden : (volume : Measure (Space d)).real (ball o r) ≠ 0 :=
    (ENNReal.toReal_pos hpos.ne' hfinite.ne).ne'
  rw [← add_div, ← hsum, div_self hden]

end MathLeanDirichletHeatKernelBounds.Internal
