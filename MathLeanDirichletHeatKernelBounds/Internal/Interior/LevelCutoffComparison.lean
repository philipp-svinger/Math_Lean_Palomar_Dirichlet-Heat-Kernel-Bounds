/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar comparisons for nonnegative level truncations and cutoffs. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MathLeanDirichletHeatKernelBounds.Internal

/-- A nonnegative level truncation is pointwise bounded in absolute value by
its input. -/
theorem levelPositivePart_abs_le_abs (k a : ℝ) (hk : 0 ≤ k) :
    |levelPositivePart k a| ≤ |a| := by
  have hnonneg : 0 ≤ levelPositivePart k a := by
    unfold levelPositivePart
    exact le_max_right _ _
  rw [abs_of_nonneg hnonneg]
  unfold levelPositivePart
  apply max_le
  · exact (sub_le_self a hk).trans (le_abs_self a)
  · exact abs_nonneg a

/-- The original increment bounds the level-truncated increment against
squared cutoff weights. -/
theorem levelPositivePart_squared_cutoff_monotone
    (k a b A B : ℝ) :
    (levelPositivePart k a - levelPositivePart k b) *
        (A ^ 2 * levelPositivePart k a - B ^ 2 * levelPositivePart k b) ≤
      (a - b) *
        (A ^ 2 * levelPositivePart k a - B ^ 2 * levelPositivePart k b) := by
  by_cases ha : k ≤ a
  · have hla : levelPositivePart k a = a - k := by
      unfold levelPositivePart
      exact max_eq_left (sub_nonneg.mpr ha)
    by_cases hb : k ≤ b
    · have hlb : levelPositivePart k b = b - k := by
        unfold levelPositivePart
        exact max_eq_left (sub_nonneg.mpr hb)
      rw [hla, hlb]
      exact le_of_eq (by ring)
    · have hb' : b ≤ k := le_of_not_ge hb
      have hlb : levelPositivePart k b = 0 := by
        unfold levelPositivePart
        exact max_eq_right (sub_nonpos.mpr hb')
      rw [hla, hlb]
      have hgap : 0 ≤ k - b := sub_nonneg.mpr hb'
      have htest : 0 ≤ A ^ 2 * (a - k) :=
        mul_nonneg (sq_nonneg A) (sub_nonneg.mpr ha)
      nlinarith [mul_nonneg hgap htest]
  · have ha' : a ≤ k := le_of_not_ge ha
    have hla : levelPositivePart k a = 0 := by
      unfold levelPositivePart
      exact max_eq_right (sub_nonpos.mpr ha')
    by_cases hb : k ≤ b
    · have hlb : levelPositivePart k b = b - k := by
        unfold levelPositivePart
        exact max_eq_left (sub_nonneg.mpr hb)
      rw [hla, hlb]
      have hgap : a - k ≤ 0 := sub_nonpos.mpr ha'
      have htest : -(B ^ 2 * (b - k)) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hb))
      have hprod : 0 ≤ (a - k) * (-(B ^ 2 * (b - k))) :=
        mul_nonneg_of_nonpos_of_nonpos hgap htest
      nlinarith
    · have hb' : b ≤ k := le_of_not_ge hb
      have hlb : levelPositivePart k b = 0 := by
        unfold levelPositivePart
        exact max_eq_right (sub_nonpos.mpr hb')
      rw [hla, hlb]
      exact le_of_eq (by ring)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
