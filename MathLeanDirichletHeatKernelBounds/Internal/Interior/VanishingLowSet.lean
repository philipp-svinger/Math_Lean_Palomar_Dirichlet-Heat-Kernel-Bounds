/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Order.OrderClosed

/-! Vanishing actual low-set volumes force an almost-everywhere lower bound. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Filter Set
open scoped ENNReal

/-- If a fixed inner set lies in every outer set, every outer level is at
least L, and the finite actual low-set measures converge to zero, then u≥L
almost everywhere on the inner set. No representative change is involved. -/
theorem ae_ge_of_lowSet_measure_tendsto_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (D : Set α) (hD : MeasurableSet D)
    (E : ℕ → Set α) (hDE : ∀ n, D ⊆ E n)
    (u : α → ℝ) (k : ℕ → ℝ) (L : ℝ) (hL : ∀ n, L ≤ k n)
    (hfinite : ∀ n, μ (E n ∩ {x | u x < k n}) < ∞)
    (hzero : Tendsto (fun n => (μ (E n ∩ {x | u x < k n})).toReal)
      atTop (nhds 0)) :
    ∀ᵐ x ∂μ.restrict D, L ≤ u x := by
  let low : Set α := D ∩ {x | u x < L}
  have hsub (n : ℕ) : low ⊆ E n ∩ {x | u x < k n} := by
    intro x hx
    exact ⟨hDE n hx.1, lt_of_lt_of_le hx.2 (hL n)⟩
  have hle (n : ℕ) : μ low ≤ μ (E n ∩ {x | u x < k n}) :=
    measure_mono (hsub n)
  have hfin : μ low < ∞ := (hle 0).trans_lt (hfinite 0)
  have hreal (n : ℕ) : (μ low).toReal ≤
      (μ (E n ∩ {x | u x < k n})).toReal :=
    ENNReal.toReal_mono (hfinite n).ne (hle n)
  have hle0 : (μ low).toReal ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hzero hreal
  have hreal0 : (μ low).toReal = 0 :=
    le_antisymm hle0 ENNReal.toReal_nonneg
  have hnull : μ low = 0 := by
    rw [← ENNReal.ofReal_toReal hfin.ne, hreal0, ENNReal.ofReal_zero]
  rw [ae_iff, Measure.restrict_apply' hD]
  simpa only [not_le, Set.inter_comm] using hnull

end MathLeanDirichletHeatKernelBounds.Internal.Interior
