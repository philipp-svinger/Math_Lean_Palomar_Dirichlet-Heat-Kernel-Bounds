/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Tactic.Linarith

/-! Countably many rational terminal windows cover a whole later time slab. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set

/-- Almost-everywhere bounds on every rational terminal window of one positive
width imply the same bound on the whole open time slab. Countability ensures
that the exceptional set is chosen once before the point and endpoint. -/
theorem ae_ge_of_rational_terminal_slabs {X : Type*} [MeasurableSpace X]
    (μ : Measure (ℝ × X)) (B : Set X) (hB : MeasurableSet B)
    (a b width A : ℝ) (hwidth : 0 < width) (u : ℝ × X → ℝ)
    (h : ∀ q : ℚ, a ≤ (q : ℝ) → (q : ℝ) ≤ b →
      ∀ᵐ z ∂μ.restrict (Ioo ((q : ℝ) - width) q ×ˢ B), A ≤ u z) :
    ∀ᵐ z ∂μ.restrict (Ioo a b ×ˢ B), A ≤ u z := by
  have hall : ∀ᵐ z ∂μ, ∀ q : ℚ, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b →
      z ∈ Ioo ((q : ℝ) - width) q ×ˢ B → A ≤ u z := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b
    · have hqAE := (ae_restrict_iff' (measurableSet_Ioo.prod hB)).mp (h q hq.1 hq.2)
      filter_upwards [hqAE] with z hz
      intro _ hzmem
      exact hz hzmem
    · exact Filter.Eventually.of_forall fun z hz _ => (hq hz).elim
  apply (ae_restrict_iff' (measurableSet_Ioo.prod hB)).mpr
  filter_upwards [hall] with z hz
  intro hzmem
  have hright : z.1 < min b (z.1 + width) :=
    lt_min hzmem.1.2 (lt_add_of_pos_right z.1 hwidth)
  obtain ⟨q, hqt, htq⟩ := exists_rat_btwn hright
  have hqa : a ≤ (q : ℝ) := (hzmem.1.1.trans hqt).le
  have hqb : (q : ℝ) ≤ b := (htq.trans_le (min_le_left _ _)).le
  have hleft : (q : ℝ) - width < z.1 := by
    have hqwidth := htq.trans_le (min_le_right _ _)
    linarith only [hqwidth]
  exact hz q ⟨hqa, hqb⟩ ⟨⟨hleft, hqt⟩, hzmem.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
