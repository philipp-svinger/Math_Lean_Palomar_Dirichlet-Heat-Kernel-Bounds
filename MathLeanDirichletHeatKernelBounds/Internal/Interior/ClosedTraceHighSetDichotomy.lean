/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith

/-! An alternative for complementary high sets of a continuous closed-time trace. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem finiteMeasure_two_high_sets_half
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (M : ℝ) (f g : α → ℝ)
    (hfg : ∀ᵐ x ∂μ, 2 * M ≤ f x + g x) :
    (μ {x | M ≤ f x}).toReal ≥ (μ univ).toReal / 2 ∨
      (μ {x | M ≤ g x}).toReal ≥ (μ univ).toReal / 2 := by
  let A : Set α := {x | M ≤ f x}
  let B : Set α := {x | M ≤ g x}
  have hcover : (univ : Set α) ≤ᵐ[μ] A ∪ B := by
    filter_upwards [hfg] with x hx
    intro _
    change M ≤ f x ∨ M ≤ g x
    by_cases hfx : M ≤ f x
    · exact Or.inl hfx
    · by_cases hgx : M ≤ g x
      · exact Or.inr hgx
      · have hfx' : f x < M := lt_of_not_ge hfx
        have hgx' : g x < M := lt_of_not_ge hgx
        linarith only [hx, hfx', hgx']
  have hmass : μ univ ≤ μ A + μ B :=
    (measure_mono_ae hcover).trans (measure_union_le A B)
  have hAfin : μ A < ∞ := measure_lt_top μ A
  have hBfin : μ B < ∞ := measure_lt_top μ B
  have hUfin : μ univ < ∞ := measure_lt_top μ univ
  have hABfin : μ A + μ B < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hAfin, hBfin⟩
  have htotal : (μ univ).toReal ≤ (μ A).toReal + (μ B).toReal := by
    rw [← ENNReal.toReal_add hAfin.ne hBfin.ne]
    exact (ENNReal.toReal_le_toReal hUfin.ne hABfin.ne).2 hmass
  have hhalf : (μ A).toReal ≥ (μ univ).toReal / 2 ∨
      (μ B).toReal ≥ (μ univ).toReal / 2 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hA, hB⟩
    linarith only [htotal, hA, hB]
  simpa only [A, B] using hhalf

/-- A lower bound for the sum of two continuous `L²` traces extends from
almost every interior time to every closed-interval time. -/
private theorem continuousOn_lp_ae_sum_lower_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {a b M : ℝ} (hab : a < b)
    (F G : ℝ → Lp ℝ 2 μ)
    (hF : ContinuousOn F (Icc a b))
    (hG : ContinuousOn G (Icc a b))
    (hFG : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ∀ᵐ x ∂μ, 2 * M ≤ (F t : α → ℝ) x + (G t : α → ℝ) x) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂μ,
      2 * M ≤ (F t : α → ℝ) x + (G t : α → ℝ) x := by
  have hFGcont : ContinuousOn (fun t : ℝ => F t + G t) (Icc a b) :=
    hF.add hG
  have hnegFGcont : ContinuousOn (fun t : ℝ => -(F t + G t)) (Icc a b) :=
    hFGcont.neg
  have hupper : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ∀ᵐ x ∂μ,
        ((-(F t + G t) : Lp ℝ 2 μ) : α → ℝ) x ≤ -(2 * M) := by
    filter_upwards [hFG] with t ht
    filter_upwards [Lp.coeFn_neg (F t + G t), Lp.coeFn_add (F t) (G t), ht]
      with x hneg hadd hsum
    simp only [Pi.neg_apply] at hneg
    rw [hneg, hadd]
    simp only [Pi.add_apply]
    exact neg_le_neg hsum
  have hclosed := continuousOn_lp_ae_upper_bound μ hab
    (fun t => -(F t + G t)) hnegFGcont hupper
  intro t ht
  filter_upwards [hclosed t ht, Lp.coeFn_neg (F t + G t),
      Lp.coeFn_add (F t) (G t)] with x hbound hneg hadd
  simp only [Pi.neg_apply] at hneg
  rw [hneg, hadd] at hbound
  simp only [Pi.add_apply] at hbound
  linarith only [hbound]

/-- At every closed time one of two non-strict high sets has half the mass. -/
theorem continuousOn_lp_ae_two_high_sets_half
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {a b M : ℝ} (hab : a < b) (F G : ℝ → Lp ℝ 2 μ)
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hFG : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ∀ᵐ x ∂μ, 2 * M ≤ (F t : α → ℝ) x + (G t : α → ℝ) x) :
    ∀ t ∈ Icc a b,
      (μ {x | M ≤ (F t : α → ℝ) x}).toReal ≥ (μ univ).toReal / 2 ∨
      (μ {x | M ≤ (G t : α → ℝ) x}).toReal ≥ (μ univ).toReal / 2 := by
  intro t ht
  exact finiteMeasure_two_high_sets_half μ M _ _
    (continuousOn_lp_ae_sum_lower_bound μ hab F G hF hG hFG t ht)

/-- The same closed-time alternative holds on any spatial subset, using the
original traces on the ambient finite measure space. -/
theorem continuousOn_lp_ae_two_high_sets_half_restrict
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (B : Set α) {a b M : ℝ} (hab : a < b) (F G : ℝ → Lp ℝ 2 μ)
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hFG : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ∀ᵐ x ∂μ, 2 * M ≤ (F t : α → ℝ) x + (G t : α → ℝ) x) :
    ∀ t ∈ Icc a b,
      ((μ.restrict B) {x | M ≤ (F t : α → ℝ) x}).toReal ≥ (μ B).toReal / 2 ∨
      ((μ.restrict B) {x | M ≤ (G t : α → ℝ) x}).toReal ≥ (μ B).toReal / 2 := by
  intro t ht
  have hsum := ae_restrict_of_ae (s := B)
    (continuousOn_lp_ae_sum_lower_bound μ hab F G hF hG hFG t ht)
  simpa only [Measure.restrict_apply_univ] using
    finiteMeasure_two_high_sets_half (μ.restrict B) M
      (F t : α → ℝ) (G t : α → ℝ) hsum

end MathLeanDirichletHeatKernelBounds.Internal.Interior
