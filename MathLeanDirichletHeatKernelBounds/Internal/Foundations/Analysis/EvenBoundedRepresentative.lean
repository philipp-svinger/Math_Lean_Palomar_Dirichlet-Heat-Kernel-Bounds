/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! An almost everywhere even bounded function admits an everywhere even bounded
measurable representative when negation preserves the measure. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Symmetrizing a measurable model and clipping to the given interval preserves
its almost everywhere class and gives pointwise symmetry and bounds. -/
theorem exists_even_bounded_measurable_representative
    {α : Type*} [MeasurableSpace α] [AddGroup α] [MeasurableNeg α]
    (μ : Measure α) (hneg : MeasurePreserving (fun x : α => -x) μ μ)
    (f : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (a b : ℝ) (hab : a ≤ b)
    (hbound : ∀ᵐ x ∂μ, a ≤ f x ∧ f x ≤ b)
    (heven : (fun x => f (-x)) =ᵐ[μ] f) :
    ∃ g : α → ℝ, Measurable g ∧ g =ᵐ[μ] f ∧
      (∀ x, g (-x) = g x) ∧ ∀ x, a ≤ g x ∧ g x ≤ b := by
  let m := hf.mk f
  have hm : Measurable m := hf.measurable_mk
  have hfm : f =ᵐ[μ] m := hf.ae_eq_mk
  have hfmneg : (fun x => f (-x)) =ᵐ[μ] (fun x => m (-x)) :=
    hneg.quasiMeasurePreserving.ae_eq_comp hfm
  let g : α → ℝ := fun x => min b (max a ((m x + m (-x)) / 2))
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · dsimp [g]
    fun_prop
  · filter_upwards [hfm, hfmneg, heven, hbound] with x hx hxneg he hb
    dsimp [g]
    rw [← hx, ← hxneg, he]
    have havg : (f x + f x) / 2 = f x := by ring
    rw [havg, max_eq_right hb.1, min_eq_right hb.2]
  · intro x
    simp only [g, neg_neg, add_comm]
  · intro x
    exact ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩

end MathLeanDirichletHeatKernelBounds.Internal
